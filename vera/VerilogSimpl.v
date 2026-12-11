From vera Require Import Verilog.
From vera Require Import Variables.
From vera Require Import Decidable.
From vera Require Import Tactics.
From vera Require Import Bitvector.
From vera Require Import Common.
Import Verilog.
Implicit Types (env : environment).
(* From vera Require VerilogSemantics. *)

From ExtLib Require Import Structures.Monads.

From Stdlib Require Import BinNums.
From Stdlib Require Import ZArith.
From Stdlib Require Import String.
From Stdlib Require Import List.

From Equations Require Import Equations.

Import MonadLetNotation.
Import ListNotations.
Import Verilog.Notations.
Local Open Scope monad_scope.
Local Open Scope string.
Local Open Scope list.
Local Open Scope verilog_scope.

#[local] Coercion Npos : positive >-> N.

Import EqNotations.
Arguments N.add _ _ : simpl never.
Arguments N.sub _ _ : simpl never.

Program Definition equalized_shiftop {env} {w1 w2}
    op
    (lhs : expression (Logic w1))
    (rhs : expression (Logic w2))
    : expression (Logic w1) :=
  Resize w1
    (ShiftOp op
      (Resize (Pos.max w1 w2) lhs)
      (Resize (Pos.max w1 w2) rhs))
    .
Solve All Obligations with lia.

Equations simpl_expr {env} {w} (e : expression w) : expression w := {
  | UnaryOp op e => UnaryOp op (simpl_expr e)
  | ArithmeticOp op lhs rhs => ArithmeticOp op (simpl_expr lhs) (simpl_expr rhs)
  | LogicalOp op lhs rhs => LogicalOp op (simpl_expr lhs) (simpl_expr rhs)
  | BitwiseOp op lhs rhs => BitwiseOp op (simpl_expr lhs) (simpl_expr rhs)
  | @ShiftOp _ w1 w2 op lhs rhs with dec (w1 = w2) => {
    | left E => ShiftOp op (simpl_expr lhs) (simpl_expr rhs)
    | right _ =>
      (* Shift operand widths must match in SMTLIB *)
      equalized_shiftop op (simpl_expr lhs) (simpl_expr rhs)
  }
  | Concatenation e1 e2 => Concatenation (simpl_expr e1) (simpl_expr e2)
  | Replication n e =>
    (* TODO: Convert replications to concats *)
    Replication n (simpl_expr e)
  | Conditional cond ifT ifF => Conditional (simpl_expr cond) (simpl_expr ifT) (simpl_expr ifF)
  | RangeSelect slice wt => RangeSelect slice wt
  | BitSelect vec idx wt => BitSelect vec (simpl_expr idx) wt
  | Resize to expr => Resize to (simpl_expr expr)
  | IntegerLiteral w val => IntegerLiteral w val
  | NamedExpression var wt => NamedExpression var wt
  }.

Fixpoint simpl_statement {env} (stmt : statement) : statement :=
  match stmt with
  | BlockingAssign lhs wf rhs => BlockingAssign lhs wf (simpl_expr rhs)
  | NonblockingAssign lhs wf rhs => NonblockingAssign lhs wf (simpl_expr rhs)
  | If cond ifT ifF => If (simpl_expr cond) (simpl_statement ifT) (simpl_statement ifF)
  | Block stmts => Block (map simpl_statement stmts)
  end.

Definition simpl_module_item {env} mi : module_item :=
  match mi with
  | Initial stmt => Initial (simpl_statement stmt)
  | AlwaysFF stmt => AlwaysFF (simpl_statement stmt)
  | AlwaysComb stmt => AlwaysComb (simpl_statement stmt)
  | ConcurrentAssertion expr => ConcurrentAssertion (simpl_expr expr)
  end.

Definition simpl_module_body {env} : list module_item -> list module_item :=
    map simpl_module_item.

Lemma simpl_module_body_writes_blocking {env} mis :
  LocationSet.Equal
    (module_body_writes_blocking (simpl_module_body mis))
    (module_body_writes_blocking mis).
Proof.
  induction mis.
  - reflexivity.
  - destruct a.
    all: expect 4.
    1, 3, 4: admit. (* TODO: initial, always_ff, concurrent assertions *)
    destruct s as [lhs rhs | | | ].
    2, 3: admit. (* TODO: NonblockingAssign, If *)
    all: simpl.
    + rewrite IHmis. reflexivity.
    + admit. (* TODO: Blocks *)
Admitted.

Lemma equalized_shiftop_reads_reads_Equal {env} w1 w2 op (lhs : expression (Logic w1)) (rhs : expression (Logic w2)) :
  LocationSet.Equal (expr_reads (equalized_shiftop op lhs rhs)) (expr_reads lhs ∪ expr_reads rhs).
Proof. reflexivity. Qed.

Lemma simpl_expr_reads_Equal {env} w (e : expression w) :
  LocationSet.Equal (expr_reads (simpl_expr e)) (expr_reads e).
Proof.
  funelim (simpl_expr e); clear Heqcall.
  all: simpl.
  all: repeat match goal with
       | [ H : LocationSet.Equal (expr_reads (simpl_expr _)) (expr_reads _) |- _ ] =>
         rewrite H
       end.
  all: try LocationSet.setdec.
  all: expect 1. (* BitSelect *)
  destruct idx.
  all: simpl in *; simp simpl_expr in *; simpl in *.
  all: try rewrite ! H.
  all: try reflexivity.
  all: expect 1.
  destruct (dec (w1 = w2)); simpl in *.
  all: rewrite H.
  all: reflexivity.
Qed.

Lemma simpl_statement_accesses {env} (s : statement) :
  LocationSet.Equal (statement_reads (simpl_statement s)) (statement_reads s) /\
  LocationSet.Equal (statement_writes_blocking (simpl_statement s)) (statement_writes_blocking s).
Proof.
  induction s as [| |w cond ifT ifF [Htr Htw] [Hfr Hfw]|body Hbody].
  - split; [apply simpl_expr_reads_Equal | reflexivity].
  - split; [apply simpl_expr_reads_Equal | reflexivity].
  - cbn. rewrite simpl_expr_reads_Equal, Htr, Hfr, Htw, Hfw. split; reflexivity.
  - induction Hbody as [|stmt body [Hr Hw] _ [IHr IHw]].
    + split; reflexivity.
    + cbn in *. rewrite Hr, Hw, IHr, IHw. split; reflexivity.
Qed.

#[program]
Definition simpl_vmodule {i o} (v : vmodule i o) : vmodule i o :=
  traceBracket ("Simplify " ++ Verilog.modName v) {|
    Verilog.modName := Verilog.modName v;
    Verilog.modEnv := Verilog.modEnv v;
    Verilog.modBody := simpl_module_body (Verilog.modBody v);
    Verilog.modWfIODisjoint := modWfIODisjoint v;
    Verilog.modWfInputsNoDup := modWfInputsNoDup v;
    Verilog.modWfOutputsNoDup := modWfOutputsNoDup v;
  |}.
Next Obligation.
  apply Sort.sort_module_items_sorted with (body := simpl_module_body (modBody v)).
  unfold simpl_module_body. rewrite Sort.sort_module_items_map.
  - rewrite Sort.sort_module_items_stable by apply module_body_sorted. reflexivity.
  - intros [stmt | stmt | stmt | expr]; cbn;
      first [apply simpl_statement_accesses | apply simpl_expr_reads_Equal].
  - intros [stmt | stmt | stmt | expr]; cbn;
      first [apply simpl_statement_accesses | reflexivity].
Qed.

From vera Require Import VerilogSemantics.
Import (notations) RegisterState.
From vera Require Import Tactics.

From Stdlib Require Import Logic.ProofIrrelevance.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import NArith.

Import CombinationalOnly.
Import EqNotations.
Local Open Scope verilog.

Lemma convert_extend_to_N from to (xbv : XBV.xbv from) val :
  (to >= from)%N ->
  XBV.to_N xbv = Some val ->
  XBV.to_N (convert to xbv) = Some val.
Proof.
  intros.
  funelim (convert to xbv); [idtac|lia|idtac].
  - destruct_rew. simpl. apply XBV.extend_to_N. assumption.
  - destruct_rew. simpl. assumption.
Qed.

Lemma convert_extend_to_N_none from to (xbv : XBV.xbv from) :
  (to >= from)%N ->
  XBV.to_N xbv = None ->
  XBV.to_N (convert to xbv) = None.
Proof.
  intros.
  funelim (convert to xbv).
  - destruct_rew. simpl. apply XBV.extend_to_N_none2. assumption.
  - lia.
  - destruct_rew. simpl. assumption.
Qed.

Lemma convert_shr_convert n1 n2 (xbv : XBV.xbv n1) shamt :
  (n2 >= n1)%N ->
  convert n1 (XBV.shr (convert n2 xbv) shamt) = XBV.shr xbv shamt.
Proof.
  intros.
  funelim (convert n2 xbv); [idtac|lia|idtac].
  all: destruct_rew; simpl.
  - funelim (convert from (XBV.shr (XBV.concat (XBV.zeros (to - from)) value) shamt)); [lia|idtac|lia].
    apply XBV.extr_shr_extend.
  - funelim (convert from (XBV.shr value shamt)); [lia|lia|idtac].
    rewrite <- eq_rect_eq. reflexivity.
Qed.

Lemma convert_shl_convert n1 n2 (xbv : XBV.xbv n1) shamt :
  (n2 >= n1)%N ->
  convert n1 (XBV.shl (convert n2 xbv) shamt) = XBV.shl xbv shamt.
Proof.
  intros.
  funelim (convert n2 xbv); [idtac|lia|idtac].
  all: destruct_rew; simpl.
  - funelim (convert from (XBV.shl (XBV.concat (XBV.zeros (to - from)) value) shamt)); [lia|idtac|lia].
    apply XBV.extr_shl_extend.
  - funelim (convert from (XBV.shl value shamt)); [lia|lia|idtac].
    rewrite <- eq_rect_eq. reflexivity.
Qed.

Lemma convert_exes n1 n2 :
  (n2 <= n1)%N ->
  convert n2 (XBV.exes n1) = XBV.exes n2.
Proof.
  intros.
  funelim (convert n2 (XBV.exes n1)).
  - lia.
  - apply XBV.extr_exes.
  - destruct_rew. reflexivity.
Qed.

Lemma eval_equalized_shiftop {env} {w1 w2} regs op (lhs : expression (Logic w1)) (rhs : expression (Logic w2)) :
  eval_expr regs (equalized_shiftop op lhs rhs)
    = eval_shiftop op (eval_expr regs lhs) (eval_expr regs rhs).
Proof.
  unfold equalized_shiftop.
  simp eval_expr. simpl.
  generalize (eval_expr regs lhs). clear lhs. intro lhs.
  generalize (eval_expr regs rhs). clear rhs. intro rhs.
  funelim (eval_shiftop op lhs rhs).
  all: simp eval_shiftop.
  all: match type of Heq with
       | (_ = Some _) => apply convert_extend_to_N with (to := Pos.max w1 w2) in Heq
       | (_ = None) => apply convert_extend_to_N_none with (to := Pos.max w1 w2) in Heq
       end; [|lia].
  all: rewrite Heq; simpl.
  - apply convert_shr_convert. lia.
  - apply convert_exes. lia.
  - apply convert_shl_convert. lia.
  - apply convert_exes. lia.
  - apply convert_shl_convert. lia.
  - apply convert_exes. lia.
Qed.

Lemma simpl_expr_correct {env} {w} regs (e : expression w) :
  eval_expr regs (simpl_expr e) = eval_expr regs e.
Proof.
  funelim (simpl_expr e).
  all: try rewrite eval_equalized_shiftop.
  all: simp eval_expr.
  all: repeat match goal with
       | [ Hinduct : forall r, eval_expr r (simpl_expr _) = eval_expr r _ |- _ ] =>
         rewrite Hinduct in *
       end.
  all: reflexivity.
Qed.

Lemma simpl_vmodule_correct init {i o} (v : vmodule i o) :
  run_vmodule (simpl_vmodule v) init = run_vmodule v init.
Proof.
  unfold run_vmodule, mk_initial_state, simpl_vmodule, simpl_module_body.
  simpl.
  
  rewrite sort_module_items_map; expect 3; cycle 1.
  {
    intros mi. destruct mi.
    all: expect 4. 1, 3, 4: admit. (* TODO initial, always_ff, concurrent assertions *)
    destruct s as [lhs rhs | | | ].
    2, 3, 4: admit. (* TODO: NonblockingAssign, If, Blocks *)
    simp module_item_reads module_item_writes_blocking statement_reads statement_writes_blocking expr_reads.
    apply simpl_expr_reads_Equal.
  }
  {
    intros mi. destruct mi.
    all: expect 4. 1, 3, 4: admit. (* TODO initial, always_ff, concurrent assertions *)
    destruct s as [lhs rhs | | | ].
    2, 3, 4: admit. (* TODO: NonblockingAssign, If, Blocks *)
    simp module_item_reads module_item_writes_blocking statement_reads statement_writes_blocking expr_reads.
    reflexivity.
  }

  destruct (sort_module_items (LocationSet.of_varset (VarSet.of_list i)) (modBody v));
    simpl; [|reflexivity].
  generalize (init // VarSet.of_list i). clear init.
  induction l; intros r; [reflexivity|].
  destruct a.
  all: expect 4. 1, 3, 4: admit. (* TODO initial, always_ff, concurrent assertions *)
  destruct s as [lhs rhs | | | ].
  2, 3, 4: admit. (* TODO: NonblockingAssign, If, Blocks *)
  simpl. simp exec_module_body exec_module_item exec_statement. simpl.
  simp exec_module_body.
  rewrite simpl_expr_correct.
  apply IHl.
Admitted.

Import ExactEquivalence.

Theorem simpl_vmodule_exact_equivalence {i o} (v : vmodule i o) :
  simpl_vmodule v ~~~ v.
Proof.
  apply equal_exact_equivalence. intro istream. now rewrite simpl_vmodule_correct.
Qed.
