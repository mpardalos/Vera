open Format
open Driver
open Cmdliner

let ( >>= ) (x : ('err, 'a) Vera.sum) (f : 'a -> ('err, 'b) Vera.sum) =
  match x with Vera.Inl e -> Vera.Inl e | Vera.Inr x -> f x

let ( let* ) = ( >>= )
let ( =<< ) a b = b >>= a

let module_of_file = ParseSlang.parse_verilog_file

let unpack = function
  | Vera.Inl msg -> failwith msg
  | Vera.Inr x -> x

let write filename pp value =
  let channel = open_out filename in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () ->
      fprintf (formatter_of_out_channel channel) "%a\n%!" pp value)

(* filename -> (inputs * outputs * module) *)
let typed_module_of_file f =
  let m = module_of_file f in
  let* (Vera.ExistT ((i, o), m)) = Vera.Typecheck.tc_vmodule m in
  Vera.Inr (i, o, Obj.magic m)

let lowered_module_of_file f =
  let* (i, o, m) = typed_module_of_file f in
  Vera.lower_verilog i o (Obj.magic m)

let smt_of_file filename =
  (* Need to tag it as left or right, doesn't matter here because we only
      translate one module *)
  let* (i, o, m) = typed_module_of_file filename in
  Vera.verilog_to_smt_general i o VerilogLeft m

let btor_of_verilog_file filename =
  let* (i, o, m) = typed_module_of_file filename in
  let* m = Vera.lower_verilog i o m in
  Vera.verilog_to_btor i o m

let to_btor filename =
  match btor_of_verilog_file filename with
  | Vera.Inl err ->
      raise (Failure (sprintf "Error: %s\n" (Util.lst_to_string err)))
  | Vera.Inr btor ->
      printf "%a\n%!" Btor2PP.btor (Vera.Btor2.Raw.of_abstract btor)

let btor_to_smt btor_filename smt_basename =
  let raw_btor = ParseBtor2.parse_file btor_filename in
  let btor = unpack (Vera.Btor2.Raw.to_abstract raw_btor) in
  let basecase = Vera.query_init_state_bad btor in
  write (smt_basename ^ ".basecase.smt2") SMTPP.SMTLib.query basecase;
  let induction = Vera.query_inductive_violation btor in
  write (smt_basename ^ ".induction.smt2") SMTPP.SMTLib.query induction

let btor_certificate_to_smt original_filename certificate_filename =
  ignore (BtorCheck.queries original_filename certificate_filename
            (Filename.remove_extension certificate_filename))

let compare ~solver ~dump_query filename1 filename2 =
  let query_result =
    let* (i1, o1, m1) = typed_module_of_file filename1 in
    let* (i2, o2, m2) = typed_module_of_file filename2 in
    Vera.equivalence_query_general i1 o1 i2 o2 m1 m2
  in
  match query_result with
  | Vera.Inl err ->
      raise (Failure (sprintf "Error: %s\n" (Util.lst_to_string err)))
  | Vera.Inr query -> (
      (match dump_query with
      | Some "-" ->
         printf "Query:\n%a\n" SMTPP.SMTLib.query query;
         flush stdout
      | Some fp ->
         let f = open_out fp in
         SMTPP.SMTLib.query (Format.formatter_of_out_channel f) query;
         close_out f;
         eprintf "Query written to %s\n" fp;
         flush stderr; flush stdout
      | _ -> ());
      printf "%s\n" (solver query))

let rec lower level filename =
  let display_or_error pp result =
    match result with
    | Vera.Inl err -> printf "Error: %s\n" (Util.lst_to_string err)
    | Vera.Inr x -> printf "%a\n" pp x
  in
  match level with
  | `Parsed ->
      display_or_error VerilogPP.Raw.vmodule
        (Vera.Inr (module_of_file filename))
  | `Typed ->
      display_or_error VerilogPP.Typed.vmodule (let* (_, _, m) = typed_module_of_file filename in Vera.Inr m)
  | `PreSMT ->
      display_or_error VerilogPP.Typed.vmodule (lowered_module_of_file filename)
  | `SMT -> display_or_error SMTPP.SMTLib.query (smt_of_file filename)

let compare_cmd =
  let open Cmdliner.Term.Syntax in
  let solver_enum =
    Arg.enum
      [
        ("z3", SMTLIB.run_query_z3);
        ("cvc5", SMTLIB.run_query_cvc5);
        ("bitwuzla", SMTLIB.run_query_bitwuzla);
        ("none", SMTLIB.run_query_dummy);
      ]
  in
  Cmd.v (Cmd.info "compare")
  @@
  let+ solver =
    Arg.(
      required
      & opt (some solver_enum) None
      & info [ "s"; "solver" ] ~docv:"SOLVER" ~doc:"Solver to use (z3, cvc5)")
  and+ dump_query =
    Arg.(
      value
      & opt (some filepath) None
      & info [ "dump-query" ] ~docv:"FILE"
          ~doc:"Dump the generated query into this file")
  and+ file_left =
    Arg.(
      required
      & pos 0 (some file) None
      & info [] ~docv:"FILE_LEFT" ~doc:"First verilog file to compare")
  and+ file_right =
    Arg.(
      required
      & pos 1 (some file) None
      & info [] ~docv:"FILE_RIGHT" ~doc:"Second verilog file to compare")
  in
  compare ~solver ~dump_query file_left file_right

let lower_cmd =
  let open Cmdliner.Term.Syntax in
  let lower_level =
    Arg.enum
      [
        ("parsed", `Parsed);
        ("typed", `Typed);
        ("pre-smt", `PreSMT);
        ("smt", `SMT);
      ]
  in
  Cmd.v (Cmd.info "lower")
  @@
  let+ lower_level =
    Arg.(
      required
      & pos 0 (some lower_level) None
      & info [] ~docv:"LEVEL" ~doc:"Level to lower to")
  and+ file = Arg.(required & pos 1 (some file) None & info [] ~docv:"FILE") in
  lower lower_level file

let verilog_to_btor_cmd =
  let open Cmdliner.Term.Syntax in
  Cmd.v
    (Cmd.info "verilog-to-btor"
       ~doc:"Print the BTOR2 encoding of a Verilog module to stdout")
  @@
  let+ file =
    Arg.(required & pos 0 (some file) None
         & info [] ~docv:"FILE" ~doc:"Verilog file to translate")
  in
  to_btor file

let btor_query_cmd =
  let open Cmdliner.Term.Syntax in
  Cmd.v
    (Cmd.info "btor-query"
       ~doc:"Write FILE.basecase.smt2 and FILE.induction.smt2, replacing the input extension")
  @@
  let+ file =
    Arg.(required & pos 0 (some file) None
         & info [] ~docv:"FILE" ~doc:"BTOR2 file to generate queries for")
  in
  btor_to_smt file (Filename.remove_extension file)

let btor_certificate_query_cmd =
  let open Cmdliner.Term.Syntax in
  Cmd.v
    (Cmd.info "btor-certificate-query"
       ~doc:"Write certificate-basecase, certificate-induction, refinement-properties, refinement-reset and refinement-transition SMT2 queries, using the certificate filename without its extension as the output prefix")
  @@
  let+ original =
    Arg.(required & pos 0 (some file) None
         & info [] ~docv:"ORIGINAL" ~doc:"Original BTOR2 file")
  and+ certificate =
    Arg.(required & pos 1 (some file) None
         & info [] ~docv:"CERTIFICATE" ~doc:"BTOR2 certificate to check")
  in
  btor_certificate_to_smt original certificate

let btor_check_cmd =
  let open Cmdliner.Term.Syntax in
  Cmd.v (Cmd.info "btor-check" ~doc:"Model check a BTOR2 file and check its safety certificate")
  @@
  let+ model = Arg.(required & pos 0 (some file) None & info [] ~docv:"MODEL")
  and+ checker = Arg.(required & opt (some string) None & info ["model-checker"]
      ~docv:"COMMAND" ~doc:"Model checker and optional arguments, e.g. rIC3 --engine ic3.")
  and+ solver = Arg.(required & opt (some (enum ["z3", `Z3; "cvc5", `Cvc5; "bitwuzla", `Bitwuzla]))
      None & info ["solver"] ~docv:"SOLVER" ~doc:"SMT solver for certificate obligations.")
  and+ out = Arg.(value & opt (some string) None & info ["output-dir"]
      ~docv:"DIR" ~doc:"New artifact directory (default MODEL.check).")
  in
  let dir = Option.value ~default:(model ^ ".check") out in
  let code =
    try BtorCheck.check model checker solver dir with
    | (Failure _ | Sys_error _ | Unix.Unix_error _ | ParseBtor2.Parse_error _) as err ->
        Printf.eprintf "%s\n%!" (Printexc.to_string err); 2
  in
  if code <> 0 then exit code

let vera_cmd =
  let envs = [
    Cmd.Env.info "VERA_MAX_MEMORY"
      ~doc:"Maximum heap memory usage in bytes. If set, the program will raise \
            an out-of-memory exception when the OCaml heap exceeds this limit."
  ] in
  Cmd.group (Cmd.info "vera" ~envs)
    [ lower_cmd; compare_cmd; verilog_to_btor_cmd; btor_query_cmd;
      btor_certificate_query_cmd; btor_check_cmd ]

let () =
  (match Sys.getenv_opt "VERA_TRACE" with
   | Some ("1" | "true" | "yes") ->
      Printf.eprintf "Enabling VERA_TRACE\n%!";
      ExtractionUtils.trace_enabled := true
  | _ -> ());
  (match Sys.getenv_opt "VERA_MAX_MEMORY" with
  | Some s ->
      Printf.eprintf "Found VERA_MAX_MEMORY=%s\n%!" s;
      let max_heap_bytes =
        match int_of_string_opt s with
        | Some n -> n
        | None ->
            Printf.eprintf "VERA_MAX_MEMORY: expected integer (bytes), got %S\n"
              s;
            exit 1
      in
      let _ =
        Gc.create_alarm (fun () ->
            let stat = Gc.quick_stat () in
            let bytes = stat.heap_words * (Sys.word_size / 8) in
            (* Printf.eprintf "GC!! (%d/%d)\n%!" bytes max_heap_bytes; *)
            if bytes > max_heap_bytes then raise Out_of_memory)
      in
      ()
  | None -> ());
  Cmd.eval vera_cmd |> exit
