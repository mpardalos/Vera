From Stdlib Require Import ZArith.
From Stdlib Require Import String.
From Stdlib Require Import Psatz.
From Stdlib Require Import List.

From Equations Require Import Equations.

From ExtLib Require Import Data.Monads.EitherMonad.
From ExtLib Require Import Data.Monads.StateMonad.
From ExtLib Require Import Programming.Show.
From ExtLib Require Import Structures.Functor.
From ExtLib Require Import Structures.MonadExc.
From ExtLib Require Import Structures.MonadState.
From ExtLib Require Import Structures.Monads.
From ExtLib Require Import Structures.Traversable.

From vera Require Import Common.
From vera Require Import Tactics.
From vera Require Import Decidable.
From vera Require Btor2.
Module ABtor2 := Btor2.Abstract.
From vera Require Import Verilog.
From vera Require Import Variables.
From vera Require Import Bitvector.

Module V := Verilog.

Derive NoConfusion for V.type V.expression.

Import EqNotations.
Import MonadLetNotation.
Import MonadState (modify).
Import ListNotations.
Local Open Scope monad_scope.
Local Open Scope string.

#[local] Existing Instance Monad_stateT.

Coercion V.Logic : positive >-> Verilog.type.

Implicit Types (venv : Verilog.environment).
Implicit Types (benv : Btor2.environment).

Definition transfer_type (t : Verilog.type) : Btor2.Sort.t :=
  match t with
  | Verilog.Logic w => Btor2.Sort.BitVec w
  end.

Coercion transfer_type : Verilog.type >-> Btor2.Sort.t.

Definition transfer_env venv : Btor2.environment :=
  fun n => fmap transfer_type (venv n).

Lemma transfer_env_valid {venv var} : V.var_valid venv var ->
  transfer_env venv (Var.varName var) = Some (Btor2.Sort.BitVec (Var.varType var)).
Proof. unfold V.var_valid, transfer_env in *. intros ->. reflexivity. Qed.

Equations transfer_expr {venv t} (e : @V.expression venv t) : result (@ABtor2.expr (transfer_env venv) (transfer_type t)) := {
  | V.ArithmeticOp op lhs rhs =>
    let* lhs' := transfer_expr lhs in
    let* rhs' := transfer_expr rhs in
    inr (match op with
      | V.ArithmeticPlus => ABtor2.Add lhs' rhs'
      | V.ArithmeticMinus => ABtor2.Sub lhs' rhs'
      | V.ArithmeticStar => ABtor2.Mul lhs' rhs'
      | V.ArithmeticSlash => ABtor2.UnsignedDiv lhs' rhs'
      | V.ArithmeticPercent => ABtor2.UnsignedRem lhs' rhs'
      end)
  | V.LogicalOp op lhs rhs =>
    let* lhs' := transfer_expr lhs in
    let* rhs' := transfer_expr rhs in
    inr (match op with
      | V.EqualsEquals => ABtor2.Eq lhs' rhs'
      | V.NotEquals => ABtor2.NEq lhs' rhs'
      | V.LogicalAnd => ABtor2.And (ABtor2.RedOr lhs') (ABtor2.RedOr rhs')
      | V.LogicalOr => ABtor2.Or (ABtor2.RedOr lhs') (ABtor2.RedOr rhs')
      end)
  | V.BitwiseOp op lhs rhs =>
    let* lhs' := transfer_expr lhs in
    let* rhs' := transfer_expr rhs in
    inr (match op with
      | V.BinaryBitwiseAnd => ABtor2.And lhs' rhs'
      | V.BinaryBitwiseOr => ABtor2.Or lhs' rhs'
      | V.BinaryBitwiseXor => ABtor2.XOr lhs' rhs'
      end)
  | @V.ShiftOp _ w1 w2 op lhs rhs =>
    let* lhs' := transfer_expr lhs in
    let* rhs' := transfer_expr rhs in
    let* E := assert_dec (w2 = w1) "Incompatible widths in btor shift" in
    let rhs' := rew [fun n => ABtor2.expr (Btor2.Sort.BitVec n)] E in rhs' in
    inr (match op with
      | V.BinaryShiftLeft => ABtor2.Sll lhs' rhs'
      | V.BinaryShiftLeftArithmetic => ABtor2.Sll lhs' rhs'
      | V.BinaryShiftRight => ABtor2.Srl lhs' rhs'
      end)
  | @V.UnaryOp _ w op operand =>
    let* operand' := transfer_expr operand in
    inr (match op as op' return ABtor2.expr (transfer_type (V.Logic (V.unaryop_result op' w))) with
      | V.UnaryPlus => operand'
      | V.UnaryNot => ABtor2.Not operand'
      | V.UnaryReduceAnd => ABtor2.RedAnd operand'
      | V.UnaryLogicalNot => ABtor2.Not (ABtor2.RedOr operand')
      end)
  | V.Conditional cond ifT ifF =>
    let* cond' := transfer_expr cond in
    let* ifT' := transfer_expr ifT in
    let* ifF' := transfer_expr ifF in
    inr (ABtor2.ITE (ABtor2.RedOr cond') ifT' ifF')
  | V.RangeSelect (Slice.Mk var hi lo wf) wt =>
    let var' := ABtor2.ExprRef (Btor2.Ref.Mk (transfer_env venv)
      (Var.varType var) (Var.varName var) (transfer_env_valid wt)) in
    inr (rew [fun n => ABtor2.expr (Btor2.Sort.BitVec n)] _ in
      ABtor2.Slice hi lo wf var')
  | V.BitSelect var (V.IntegerLiteral _ idx) wt =>
    let* idx := opt_to_sum "Xs in btor bit-select index" (XBV.to_N idx) in
    assert_dec (idx < Npos (Var.varType var))%N "Out-of-bounds btor bit-select";;
    let var' := ABtor2.ExprRef (Btor2.Ref.Mk (transfer_env venv)
      (Var.varType var) (Var.varName var) (transfer_env_valid wt)) in
    inr (rew [fun n => ABtor2.expr (Btor2.Sort.BitVec n)] _ in
      ABtor2.Slice idx idx _ var')
  | V.BitSelect _ _ _ => inl "Unexpected variable bit-select in btor translation"
  | V.Concatenation lhs rhs =>
    let* lhs' := transfer_expr lhs in
    let* rhs' := transfer_expr rhs in
    inr (rew [fun n => ABtor2.expr (Btor2.Sort.BitVec n)] _ in
      ABtor2.Concat lhs' rhs')
  | V.Replication _ _ => inl "Unexpected replication in btor translation"
  | @V.Resize _ from to e with dec (to <= from)%positive => {
    | left prf =>
      let* e' := transfer_expr e in
      inr (rew [fun n => ABtor2.expr (Btor2.Sort.BitVec n)]
        _ in ABtor2.Slice (Pos.pred_N to) 0 _ e')
    | right prf =>
      let* e' := transfer_expr e in
      inr (rew [fun n => ABtor2.expr (Btor2.Sort.BitVec n)]
        _ in ABtor2.UnsignedExtend (to - from)%positive e')
  }
  | V.IntegerLiteral _ xbv =>
    match XBV.to_bv xbv with
    | Some bv => inr (ABtor2.Constant bv)
    | None => inl "Unexpected X literal in btor translation"
    end
  | V.NamedExpression var wt =>
    inr (ABtor2.ExprRef (Btor2.Ref.Mk (transfer_env venv) (Var.varType var) (Var.varName var) (transfer_env_valid wt)))
}.
Solve All Obligations with lia.

Record partial_state {benv} := {
  pstateSort : Btor2.Sort.t;
  pstateInit : option (ABtor2.expr pstateSort);
  pstateNext : option (ABtor2.expr pstateSort);
}.

Record btor_partial {benv} := {
  operators : list ABtor2.operatorVar;
  states : StrMap.t partial_state;
  properties : list (ABtor2.expr (Btor2.Sort.BitVec 1))
}.

Definition btor_partialM {benv} := stateT btor_partial result.

Definition set_initial {benv s} (name : Btor2.name) (expr : ABtor2.expr s) : btor_partialM unit :=
  let* st := get (m := btor_partialM) in
  match StrMap.find name (states st) with
  | None =>
      assert_dec (benv name = Some s) ("Invalid sort for " ++ name);;
      put (T:=btor_partial) {|
        states := StrMap.add name {|
          pstateInit := Some expr;
          pstateNext := None;
        |} (states st);
        operators := operators st; properties := properties st
      |}
  | Some var =>
    assert_dec (pstateInit var = None) ("Double initialisation of " ++ name);;
    let* sorts_eq := assert_dec (pstateSort var = s) ("Conflicting sorts at init and next for " ++ name) in
    put (T:=btor_partial) {|
      states := StrMap.add name {|
        pstateInit := Some expr;
        pstateNext := rew [fun t => option (ABtor2.expr t)] sorts_eq in pstateNext var;
      |} (states st);
      operators := operators st; properties := properties st
    |}
  end.

Definition set_next {benv s} (name : Btor2.name) (expr : ABtor2.expr s) : btor_partialM unit :=
  let* st := get (m := btor_partialM) in
  let* init :=
    match StrMap.find name (states st) with
    | None =>
        assert_dec (benv name = Some s) ("Invalid sort for " ++ name);;
        ret None
    | Some var =>
        assert_dec (pstateNext var = None) ("Multiple next-state assignments to " ++ name);;
        let* sorts_eq := assert_dec (pstateSort var = s) ("Conflicting sorts at init and next for " ++ name) in
        ret (rew [fun t => option (ABtor2.expr t)] sorts_eq in pstateInit var)
    end in
  put (T:=btor_partial) {|
    states := StrMap.add name {| pstateInit := init; pstateNext := Some expr |} (states st);
    operators := operators st; properties := properties st
  |}.

Definition add_operator {benv} (op : @ABtor2.operatorVar benv) : btor_partialM unit :=
  let* st := get in
  put (T:=btor_partial) {|
    (* Might want to construct this list backwards and flip at the end *)
    operators := (operators st) ++ [op];
    states := states st; properties := properties st
  |}.

Equations transfer_module_item {venv} : @Verilog.module_item venv -> @btor_partialM (transfer_env venv) unit := {
  | V.Initial (V.BlockingAssign (V.AssignVar lhs wt_lhs) wf rhs) =>
    let* rhs' := lift (transfer_expr rhs) in
    set_initial (Var.varName lhs) rhs'
  | V.AlwaysFF (V.NonblockingAssign (V.AssignVar lhs wt_lhs) wf rhs) =>
    let* rhs' := lift (transfer_expr rhs) in
    set_next (Var.varName lhs) rhs'
  | V.AlwaysComb (V.BlockingAssign (V.AssignVar lhs wt_lhs) wf rhs) =>
    let* rhs' := lift (transfer_expr rhs) in
    add_operator {|
      ABtor2.operatorName := Var.varName lhs;
      ABtor2.operatorExpr := rhs';
      ABtor2.operatorWf := transfer_env_valid wt_lhs
    |}
  | V.ConcurrentAssertion expr =>
    let* expr' := lift (transfer_expr expr) in
    let* st := get (m := btor_partialM) in
    put (T:=btor_partial) {|
      properties := ABtor2.Not expr' :: properties st;
      operators := operators st; states := states st
    |}
  | mi => raise ("Unexpected module item in btor translation: " ++ to_string mi)
}.

Definition transfer_module_body {venv} (mis : list Verilog.module_item) : @btor_partialM (transfer_env venv) unit :=
  mapT transfer_module_item mis;; ret tt.

#[program]
Definition state_of_partial {benv} (name : Btor2.name) (p : partial_state) : result ABtor2.stateVar :=
  match p with
  | {| pstateInit := None |} => inl "Missing state init"
  | {| pstateNext := None |} => inl "Missing state next"
  | {| pstateInit := Some init ; pstateNext := Some next |} =>
    let* wf := assert_dec (benv name = Some (pstateSort p)) "Invalid sort in state" in
    inr {|
      ABtor2.stateName := name;
      ABtor2.stateSort := pstateSort p;
      ABtor2.stateInit := init;
      ABtor2.stateNext := next;
      ABtor2.stateWf := wf
    |}
  end.

#[program]
Definition btor_of_partial {benv} (inputs : list Btor2.name) (p : @btor_partial benv) : result ABtor2.btor :=
  let* states := mapT (uncurry state_of_partial) (StrMap.elements (states p)) in
  let available := ABtor2.input_state_names inputs states in
  (* TODO: We might be able to skip this check. It should follow from sortedness of the Verilog *)
  let* sorted := assert_dec (ABtor2.operators_sorted available (operators p))
    "BTOR operators are not in dependency order" in
  let* unique := assert_dec (NoDup (inputs ++ map ABtor2.stateName states ++ map ABtor2.operatorName (operators p)))
    "Duplicate BTOR name" in
  let* inputs_wf := assert_dec (Forall (fun n => exists s, benv n = Some s) inputs)
    "Undeclared BTOR input" in
  inr {|
    ABtor2.btorInputs := inputs;
    ABtor2.btorOperators := operators p;
    ABtor2.btorStates := states;
    ABtor2.btorProperties := properties p;
    ABtor2.btorOperatorsSorted := sorted;
    ABtor2.btorNoDupNames := unique;
    ABtor2.btorInputsWf := inputs_wf;
  |}.
Next Obligation. (* No undefined vars *) Admitted.

Definition verilog_to_btor {i o} (v : V.vmodule i o) : result ABtor2.btor :=
  let* partial := execStateT (transfer_module_body (V.modBody v))
    {| operators := []; states := StrMap.empty _; properties := [] |} in
  btor_of_partial (map Var.varName (V.module_inputs v)) partial.
