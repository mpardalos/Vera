From Stdlib Require Import BinIntDef.
From Stdlib Require Import BinNums.
From Stdlib Require Import FSets.
From Stdlib Require Import List.
From Stdlib Require Import Program.
From Stdlib Require Import Psatz.
From Stdlib Require Import String.
From Stdlib Require Import ZArith.
From Stdlib Require Import Sorting.Permutation.

From Equations Require Import Equations.
From ExtLib Require Import Data.List.
From ExtLib Require Import Data.Monads.EitherMonad.
From ExtLib Require Import Data.Monads.StateMonad.
From ExtLib Require Import Data.String.
From ExtLib Require Import Structures.Applicative.
From ExtLib Require Import Structures.Functor.
From ExtLib Require Import Structures.MonadExc.
From ExtLib Require Import Structures.MonadState.
From ExtLib Require Import Structures.Monads.
From ExtLib Require Import Structures.Monoid.
From ExtLib Require Import Structures.Traversable.
From ExtLib Require Import Programming.Show.

From vera Require SMTLib.
Import SMTLib (Sort_BitVec, Sort_Bool).

From vera Require Import Verilog.
From vera Require Import Variables.
From vera Require Import Common.
From vera Require Import Bitvector.
From vera Require Import VerilogSMT.
From vera Require Import SMTLib.
From vera Require Import Decidable.
From vera Require Import Tactics.
From vera Require VerilogSemantics.
Import VerilogSemantics.Sort.

Import ListNotations.
Import CommonNotations.
Import MonadLetNotation.
Import FunctorNotation.
Import EqNotations.
Import Verilog.Notations.
Local Open Scope monad_scope.

Implicit Types (env : Verilog.environment).

#[local] Coercion Npos : positive >-> N.

Local Definition smtname := nat.
Local Definition width := N.

Local Obligation Tactic := intros.
Equations cast_from_to (from to: N) (t : SMTLib.term (Sort_BitVec from)) : SMTLib.term (Sort_BitVec to) :=
  cast_from_to from 0 t => SMTLib.Term_BVLit _ (BV.of_bits []);
  cast_from_to from to t with dec (from < to)%N => {
    | left lt => rew [fun n => SMTLib.term (Sort_BitVec n)] _ in SMTLib.Term_BVConcat (SMTLib.Term_BVLit _ (BV.zeros (to - from))) t
    | right ge => rew [fun n => SMTLib.term (Sort_BitVec n)] _ in SMTLib.Term_BVExtract (to - 1) 0 _ t
    }
.
Next Obligation. lia. Qed.
Next Obligation. lia. Qed.
Next Obligation. lia. Qed.

Definition static_value {env w} (expr : Verilog.expression w) : option N :=
  match expr with
  | Verilog.IntegerLiteral _ val => XBV.to_N val
  | _ => None
  end.

Definition statically_in_bounds {env w} (max_val : N) (expr : Verilog.expression (Verilog.Logic w)) : Prop :=
  opt_prop (fun v => v < max_val)%N (static_value expr) \/ ((2 ^ w) < max_val)%N.

Definition smt_var_info : Type := (smtname * width).

Section expr_to_smt.
  Variable tag : VarTag.

  Definition var_to_smt (var : Var.t): (SMTLib.term (Sort_BitVec (Var.varType var))) :=
    SMTLib.Term_Const (verilog_to_smt_var tag var).

  Definition smt_select_bit {w}
    (vec_smt : SMTLib.term (Sort_BitVec w))
    (idx : N)
    : SMTLib.term (Sort_BitVec 1):=
    rew [fun n => SMTLib.term (SMTLib.Sort_BitVec n)] (N.add_sub 1 idx) in
      SMTLib.Term_BVExtract idx idx (N.le_refl idx) vec_smt.

  Equations arithmeticop_to_smt {w} :
      Verilog.arithmeticop ->
      SMTLib.term (Sort_BitVec w) ->
      SMTLib.term (Sort_BitVec w) ->
      (SMTLib.term (Sort_BitVec w)) :=
    arithmeticop_to_smt Verilog.ArithmeticPlus lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVAdd lhs rhs;
    arithmeticop_to_smt Verilog.ArithmeticMinus lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVAdd lhs (SMTLib.Term_BVUnaryOp SMTLib.BVNeg rhs);
    arithmeticop_to_smt Verilog.ArithmeticStar lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVMul lhs rhs;
    arithmeticop_to_smt Verilog.ArithmeticSlash lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVUDiv lhs rhs;
    arithmeticop_to_smt Verilog.ArithmeticPercent lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVURem lhs rhs;
    .

  Definition smt_to_bool {w} (t : SMTLib.term (Sort_BitVec w)) : SMTLib.term (Sort_BitVec 1) :=
    SMTLib.Term_ITE
      (SMTLib.Term_Eq t (SMTLib.Term_BVLit w (BV.zeros w)))
      (SMTLib.Term_BVLit 1 (BV.zeros 1))
      (SMTLib.Term_BVLit 1 (BV.ones 1)).
    
  Equations logicalop_to_smt {w} :
      Verilog.logicalop ->
      SMTLib.term (Sort_BitVec w) ->
      SMTLib.term (Sort_BitVec w) ->
      (SMTLib.term (Sort_BitVec 1)) :=
    logicalop_to_smt Verilog.EqualsEquals lhs rhs :=
      SMTLib.Term_ITE (SMTLib.Term_Eq lhs rhs)
        (SMTLib.Term_BVLit 1 (BV.ones 1))
        (SMTLib.Term_BVLit 1 (BV.zeros 1));
    logicalop_to_smt Verilog.NotEquals lhs rhs :=
      SMTLib.Term_ITE (SMTLib.Term_Eq lhs rhs)
        (SMTLib.Term_BVLit 1 (BV.zeros 1))
        (SMTLib.Term_BVLit 1 (BV.ones 1));
    logicalop_to_smt Verilog.LogicalAnd lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVAnd (smt_to_bool lhs) (smt_to_bool rhs);
    logicalop_to_smt Verilog.LogicalOr lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVOr (smt_to_bool lhs) (smt_to_bool rhs);
    .

  Equations shiftop_to_smt {w} : Verilog.shiftop -> SMTLib.term (Sort_BitVec w) -> SMTLib.term (Sort_BitVec w) -> (SMTLib.term (Sort_BitVec w)) :=
    shiftop_to_smt Verilog.BinaryShiftLeft lhs rhs :=
      (SMTLib.Term_BVBinOp SMTLib.BVShl lhs rhs);
    shiftop_to_smt Verilog.BinaryShiftLeftArithmetic lhs rhs :=
      (SMTLib.Term_BVBinOp SMTLib.BVShl lhs rhs);
    shiftop_to_smt Verilog.BinaryShiftRight lhs rhs :=
      (SMTLib.Term_BVBinOp SMTLib.BVShr lhs rhs);
  .

  Equations bitwiseop_to_smt {w} : Verilog.bitwiseop -> SMTLib.term (Sort_BitVec w) -> SMTLib.term (Sort_BitVec w) -> SMTLib.term (Sort_BitVec w) :=
    bitwiseop_to_smt Verilog.BinaryBitwiseOr lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVOr lhs rhs;
    bitwiseop_to_smt Verilog.BinaryBitwiseXor lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVXor lhs rhs;
    bitwiseop_to_smt Verilog.BinaryBitwiseAnd lhs rhs :=
      SMTLib.Term_BVBinOp SMTLib.BVAnd lhs rhs
  .

  Equations unaryop_to_smt {w : positive} (op : Verilog.unaryop) : SMTLib.term (Sort_BitVec w) -> (SMTLib.term (Sort_BitVec (Verilog.unaryop_result op w))) :=
    unaryop_to_smt Verilog.UnaryPlus operand :=
      operand ;
    (* unaryop_to_smt Verilog.UnaryMinus operand := *)
    (*   ret (SMTLib.Term_BVUnaryOp SMTLib.BVNeg operand); *)
    unaryop_to_smt Verilog.UnaryNot operand :=
      (SMTLib.Term_BVUnaryOp SMTLib.BVNot operand) ;
    unaryop_to_smt Verilog.UnaryReduceAnd operand :=
      SMTLib.Term_ITE
        (SMTLib.Term_Eq operand (SMTLib.Term_BVLit w (BV.ones w)))
        (SMTLib.Term_BVLit 1 (BV.ones 1))
        (SMTLib.Term_BVLit 1 (BV.zeros 1)) ;
    unaryop_to_smt Verilog.UnaryLogicalNot operand :=
      SMTLib.Term_ITE
        (SMTLib.Term_Eq operand (SMTLib.Term_BVLit w (BV.zeros w)))
        (SMTLib.Term_BVLit 1 (BV.ones 1))
        (SMTLib.Term_BVLit 1 (BV.zeros 1))
  .

  Definition conditional_to_smt {w_val}
    (cond_type : N) (cond : SMTLib.term (Sort_BitVec cond_type)) (ifT ifF : SMTLib.term (Sort_BitVec w_val))
    : SMTLib.term (Sort_BitVec w_val) :=
    SMTLib.Term_ITE
      (SMTLib.Term_Not (SMTLib.Term_Eq cond (SMTLib.Term_BVLit _ (BV.zeros cond_type))))
      ifT ifF
  .

  Definition type_to_sort (t : Verilog.type) : SMTLib.sort :=
    match t with Verilog.Logic w => Sort_BitVec w end.

  Equations expr_to_smt {env t} : Verilog.expression t -> result (SMTLib.term (type_to_sort t)) :=
    expr_to_smt (Verilog.UnaryOp op operand) :=
      let* operand_smt := expr_to_smt operand in
      ret (unaryop_to_smt op operand_smt) ;
    expr_to_smt (Verilog.ArithmeticOp op lhs rhs) :=
      let* lhs_smt := expr_to_smt lhs in
      let* rhs_smt := expr_to_smt rhs in
      ret (arithmeticop_to_smt op lhs_smt rhs_smt);
    expr_to_smt (Verilog.LogicalOp op lhs rhs) :=
      let* lhs_smt := expr_to_smt lhs in
      let* rhs_smt := expr_to_smt rhs in
      ret (logicalop_to_smt op lhs_smt rhs_smt);
    expr_to_smt (Verilog.BitwiseOp op lhs rhs) :=
      let* lhs_smt := expr_to_smt lhs in
      let* rhs_smt := expr_to_smt rhs in
      ret (bitwiseop_to_smt op lhs_smt rhs_smt);
    expr_to_smt (Verilog.ShiftOp op lhs rhs) :=
      let* lhs_smt := expr_to_smt lhs in
      let* rhs_smt := expr_to_smt rhs in
      let* e := assert_dec _ "Incompatible widths in shift"%string in
      ret (shiftop_to_smt op lhs_smt (rew [fun n => SMTLib.term (SMTLib.Sort_BitVec n)] e in rhs_smt));
    expr_to_smt (Verilog.Concatenation e1 e2) :=
      let* e1_smt := expr_to_smt e1 in
      let* e2_smt := expr_to_smt e2 in
      ret (SMTLib.Term_BVConcat e1_smt e2_smt);
    expr_to_smt (Verilog.Replication _ _) :=
      raise "Unexpected replication in VerilogToSMT stage"%string ;
    expr_to_smt (@Verilog.Conditional _ w_val w_cond cond ifT ifF) :=
      let cond_type := Npos w_cond in
      let* cond_smt := expr_to_smt cond in
      let* ifT_smt := expr_to_smt ifT in
      let* ifF_smt := expr_to_smt ifF in
      ret (conditional_to_smt cond_type cond_smt ifT_smt ifF_smt);
    expr_to_smt (Verilog.RangeSelect (Slice.Mk vec hi lo wf) _) :=
      let vec_smt := var_to_smt vec in
      ret (rew [fun n => SMTLib.term (Sort_BitVec n)] _ in SMTLib.Term_BVExtract hi lo (proj1 wf) vec_smt);
    expr_to_smt (Verilog.BitSelect vec (Verilog.IntegerLiteral w xbv_idx) _) :=
      let vec_smt := var_to_smt vec in
      let* idx := opt_to_sum "Xs in BitSelect index"%string (XBV.to_N xbv_idx) in
      assert_dec (idx < Var.varType vec)%N "Out-of-bounds bit-select"%string ;;
      ret (smt_select_bit vec_smt idx);
    expr_to_smt (Verilog.BitSelect vec _ _) :=
      raise "Unexpected variable bit-select in VerilogToSMT stage"%string;
    expr_to_smt (@Verilog.Resize _ from to expr) :=
      let* expr_smt := expr_to_smt expr in
      ret (cast_from_to from to expr_smt);
    expr_to_smt (Verilog.IntegerLiteral w val) :=
      let* bv_val := opt_to_sum "Xs in VerilogToSMT stage"%string (XBV.to_bv val) in
      ret (SMTLib.Term_BVLit w bv_val);
    expr_to_smt (Verilog.NamedExpression var _) :=
      ret (var_to_smt var)
  .

  Next Obligation. rewrite N.succ_pos_spec. lia. Qed.

  Arguments N.add _ _ : simpl never.
  Arguments N.sub _ _ : simpl never.

  Equations assign_target_to_smt {env t} : Verilog.assign_target t -> result (SMTLib.term (type_to_sort t)) :=
    assign_target_to_smt (Verilog.AssignSlice (Slice.Mk var hi lo wf) _) :=
      ret (rew [fun n => SMTLib.term (Sort_BitVec n)] _ in SMTLib.Term_BVExtract hi lo (proj1 wf) (var_to_smt var));
    assign_target_to_smt (Verilog.AssignBit (Location.Mk vec idx) wf _) :=
      let vec_smt := var_to_smt vec in
      ret (smt_select_bit vec_smt idx);
    assign_target_to_smt (Verilog.AssignVar var _) :=
      ret (var_to_smt var);
    assign_target_to_smt (Verilog.AssignConcat e1 e2) :=
      let* e1_smt := assign_target_to_smt e1 in
      let* e2_smt := assign_target_to_smt e2 in
      ret (SMTLib.Term_BVConcat e1_smt e2_smt);
  .

  Next Obligation. rewrite N.succ_pos_spec. lia. Qed.

  Equations transfer_module_item {env} : Verilog.module_item -> result (SMTLib.term Sort_Bool) :=
    transfer_module_item (Verilog.Initial _) :=
      inl "Unexpected initial block in VerilogToSMT"%string;
    transfer_module_item (Verilog.AlwaysComb (Verilog.BlockingAssign lhs _ rhs)) :=
      let* lhs_smt := assign_target_to_smt lhs in
      let* rhs_smt := expr_to_smt rhs in
      ret (SMTLib.Term_Eq lhs_smt rhs_smt);
    (* TODO: NonblockingAssign *)
    transfer_module_item (Verilog.AlwaysComb (Verilog.NonblockingAssign _ _ _)) :=
      inl "Unexpected nonblocking assignment in VerilogToSMT"%string;
    transfer_module_item (Verilog.AlwaysComb (Verilog.Block stmt)) :=
      inl "Unexpected Block in VerilogToSMT"%string;
    transfer_module_item (Verilog.AlwaysComb (Verilog.If _ _ _)) :=
      inl "Unexpected If in VerilogToSMT"%string;
    transfer_module_item (Verilog.AlwaysFF _) :=
      inl "Unexpected initial block in VerilogToSMT"%string;
    transfer_module_item (Verilog.ConcurrentAssertion _) :=
      inl "Unexpected concurrent assertion in VerilogToSMT"%string
  .

  Equations transfer_module_body {env} : list Verilog.module_item -> result (list (SMTLib.term Sort_Bool)) :=
    transfer_module_body [] := ret [];
    transfer_module_body (hd :: tl) :=
      let* a := transfer_module_item hd in
      let* b := transfer_module_body tl in
      ret (a :: b)
  .
End expr_to_smt.

Definition mk_declarations : list (Var.t * smtname) -> list (smtname * SMTLib.sort) :=
  map (fun '(var, name) => (name, SMTLib.Sort_BitVec (Var.varType var))).

Definition assert_permutation {A} `{forall (x y : A), DecProp (x = y)}
  (l1 l2 : list A) (nodup1 : NoDup l1) : option (Permutation l1 l2) :=
  match dec (length l2 <= length l1), dec (incl l1 l2) with
  | left prf1, left prf2 => Some (NoDup_Permutation_bis nodup1 prf1 prf2)
  | _, _ => None
  end.

Definition verilog_to_smt {i o} (name_tag : VarTag) (vmodule : Verilog.vmodule i o) : result SMTLib.query :=
  traceBracket ("To SMT " ++ Verilog.modName vmodule) (
    assert_dec
      (module_items_sorted (LocationSet.of_varset (VarSet.of_list i)) (Verilog.modBody vmodule))
      "Module items unsorted"%string;;
    assert_dec
      (LocationSet.of_varset (VarSet.of_list o) ⊆ Verilog.module_writes_blocking vmodule)%verilog
      "Undriven outputs"%string;;
    transfer_module_body name_tag (Verilog.modBody vmodule)
  )
.
