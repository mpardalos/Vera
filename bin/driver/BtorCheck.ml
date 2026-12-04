(* The five obligations are the premises of certificate_check_sound. *)
let queries original_file certificate_file prefix =
  let unpack = function Vera.Inl msg -> failwith msg | Vera.Inr x -> x in
  let queries = unpack (Vera.get_certificate_check_queries
                          (ParseBtor2.parse_file original_file)
                          (ParseBtor2.parse_file certificate_file)) in
  let write name query =
    let path = prefix ^ "." ^ name ^ ".smt2" in
    Out_channel.with_open_text path (fun oc ->
        Format.fprintf (Format.formatter_of_out_channel oc) "%a%!"
          SMTPP.SMTLib.query query);
    name, path
  in
  [ write "certificate-basecase" queries.certificate_basecase;
    write "certificate-induction" queries.certificate_induction;
    write "refinement-properties" queries.refinement_properties;
    write "refinement-reset" queries.refinement_reset;
    write "refinement-transition" queries.refinement_transition ]

let run program args stdout_path stderr_path =
  In_channel.with_open_bin "/dev/null" (fun input ->
      Out_channel.with_open_bin stdout_path (fun output ->
          Out_channel.with_open_bin stderr_path (fun errors ->
              let pid = Unix.create_process program (Array.of_list (program :: args))
                  (Unix.descr_of_in_channel input) (Unix.descr_of_out_channel output)
                  (Unix.descr_of_out_channel errors) in
              snd (Unix.waitpid [] pid))))

let require_file path =
  if (Unix.stat path).st_size = 0 then failwith ("empty witness: " ^ path)

let record path value =
  Out_channel.with_open_text path (fun oc -> Printf.fprintf oc "%s\n" value)

let read path = In_channel.with_open_text path In_channel.input_all

(* Solver models can be large. Leave the answer on disk and inspect its header. *)
let solver_answer path =
  In_channel.with_open_text path (fun ic ->
      let rec next_line () =
        match In_channel.input_line ic with
        | None -> None
        | Some line ->
            let line = String.trim line in
            if line = "" then next_line () else Some line
      in
      let answer = next_line () in
      match answer, next_line () with
      | Some "unsat", None -> `Unsat
      | Some "unknown", None -> `Unknown
      | Some "sat", Some header when String.starts_with ~prefix:"(" header -> `Sat
      | _ -> failwith ("unexpected solver response in " ^ path))

let check model checker solver dir =
  Unix.mkdir dir 0o755;
  let file = Filename.concat dir in
  let cert = file "certificate.btor2" and cex = file "counterexample.btorw" in
  Out_channel.with_open_text (file "timings.tsv") (fun timings ->
      let timed name f =
        let start = Unix.gettimeofday () in
        Fun.protect f ~finally:(fun () ->
            Printf.fprintf timings "%s\t%.6f\n%!" name (Unix.gettimeofday () -. start))
      in
      let status = timed "model-check" (fun () ->
          let quote = Filename.quote in
          Unix.system (Printf.sprintf "( %s %s %s %s ) </dev/null >%s 2>%s"
            checker (quote model) (quote cex) (quote cert)
            (quote (file "checker.stdout")) (quote (file "checker.stderr")))) in
      match status with
      | Unix.WEXITED 10 ->
          record (file "checker.result") "unsafe";
          require_file cex; print_endline "counterexample"; 10
      | Unix.WEXITED 0 when String.trim (read (file "checker.stdout")) = "unknown" ->
          record (file "checker.result") "unknown";
          print_endline "checker-unknown"; 11
      | Unix.WEXITED 20 ->
          record (file "checker.result") "safe";
          require_file cert;
          let obligations = timed "generate-queries" (fun () ->
              queries model cert (file "certificate")) in
          let program, args = match solver with
            | `Z3 -> "z3", ["-model"]
            | `Cvc5 -> "cvc5", ["--dump-models"]
            | `Bitwuzla -> "bitwuzla", ["--produce-models"; "--print-model"]
          in
          let check_one (name, query) =
            let output = file (name ^ ".stdout") in
            let status = timed name (fun () ->
                run program (args @ [query]) output (file (name ^ ".stderr"))) in
            if status <> Unix.WEXITED 0 then failwith (program ^ " failed on " ^ name);
            match solver_answer output with
            | `Unsat -> 0
            | `Unknown -> 12
            | `Sat ->
                Sys.rename output (file (name ^ ".model"));
                1
          in
          let results = List.map check_one obligations in
          if List.mem 1 results then (print_endline "rejected"; 1)
          else if List.mem 12 results then (print_endline "solver-unknown"; 12)
          else (print_endline "verified"; 0)
      | _ -> failwith ("unexpected model checker exit; see " ^ file "checker.stderr"))
