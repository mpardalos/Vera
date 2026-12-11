From Stdlib Require Import BinNat.
From Stdlib Require Import String.
From Stdlib Require Import Nat.
From Stdlib Require Import Structures.OrderedTypeEx.
From Stdlib Require Import Structures.OrdersAlt.
From Stdlib Require Import List.
From Stdlib Require Streams.
Import Streams (Stream).
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Relations.
From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Psatz.
From Stdlib Require Import Logic.ProofIrrelevance.
From Stdlib Require Import Morphisms.
From Stdlib Require Import Setoid.

From vera Require Import Verilog.
From vera Require Import Variables.
Import Verilog.
From vera Require Import Common.
From vera Require Import Bitvector.
Import (notations) XBV.
Import RawXBV (bit(..)).
From vera Require Import Tactics.
From vera Require Import Decidable.

From Equations Require Import Equations.

From ExtLib Require Import Programming.Show.
From ExtLib Require Import Structures.Monads.
From ExtLib Require Import Structures.Traversable.
From ExtLib Require Import Structures.MonadExc.
From ExtLib Require Import Data.Monads.OptionMonad.
From ExtLib Require Import Data.List.

Import ListNotations.
Import MonadLetNotation.
Import SigTNotations.
Import Verilog.Notations.
Import EqNotations.
Local Open Scope monad_scope.
Local Open Scope bv_scope.
Local Open Scope verilog.

Set Bullet Behavior "Strict Subproofs".

Arguments N.add _ _ : simpl never.
Arguments N.sub _ _ : simpl never.

#[local] Coercion Npos : positive >-> N.

Implicit Types (env : environment).

Derive NoConfusion for Verilog.type.

Definition interp_type (x : Verilog.type) : Type :=
  match x with
  | Logic n => XBV.xbv n
  end.

Module RegisterState.
  Definition register_state := forall var, XBV.xbv (Var.varType var).

  #[global]
  Notation t := register_state.

  #[global]
  Notation execution := t.

  Definition get_location (st : t) (loc : Location.t) : RawXBV.bit :=
    XBV.bitOf (Location.idx loc) (st (Location.var loc)).

  Definition get_slice {w} (st : t) (slice : Slice.t w) : XBV.xbv w :=
    XBV.extr (st (Slice.get_var slice)) (Slice.get_lo slice) w.

  Definition empty : RegisterState.t := fun var => XBV.exes (Var.varType var).

  Lemma empty_get var : empty var = XBV.exes (Var.varType var).
  Proof. cbv. reflexivity. Qed.

  Definition set_reg (var : Var.t) (value : XBV.xbv (Var.varType var)) (r : register_state) : register_state :=
    fun var' => match dec (var = var') with
           | left e => match e with
                      | eq_refl => value
                      end
           | right _ => r var'
           end.

  Definition set_location (loc : Location.t) (wf : (Location.idx loc < Var.varType (Location.var loc))%N) (bit : RawXBV.bit) (r : register_state) : register_state :=
    set_reg (Location.var loc) (XBV.set_bit (r (Location.var loc)) (Location.idx loc) bit wf) r.

  Definition set_slice {w} (slice : Slice.t w) (value : XBV.xbv w) (r : register_state) : register_state :=
    set_reg (Slice.get_var slice) (XBV.set_slice (r (Slice.get_var slice)) (Slice.get_lo slice) value (Slice.wf_width slice)) r.

  Equations set_target {env t} (target : Verilog.assign_target t) (value : interp_type t) (regs : register_state) : register_state :=
    set_target (Verilog.AssignVar var) value regs :=
      RegisterState.set_reg var value regs ;
    set_target (Verilog.AssignBit loc wf _) value regs :=
      RegisterState.set_location loc wf (XBV.bitOf 0 value) regs ;
    set_target (Verilog.AssignSlice slice) value regs :=
      RegisterState.set_slice slice value regs ;
    set_target (@Verilog.AssignConcat w1 w2 t1 t2) value regs :=
      set_target t1 (XBV.extr value w2 w1) (set_target t2 (XBV.extr value 0 w2) regs)
    .

  Lemma set_reg_get_in var val regs :
    set_reg var val regs var = val.
  Proof.
    unfold set_reg.
    autodestruct; [|contradiction].
    rewrite (proof_irrelevance _ e eq_refl).
    reflexivity.
  Qed.

  #[global]
  Hint Rewrite RegisterState.set_reg_get_in : register_state.

  Lemma set_reg_get_out var1 var2 val regs :
    var1 <> var2 ->
    set_reg var1 val regs var2 = regs var2.
  Proof.
    intros.
    unfold set_reg.
    autodestruct; [contradiction|].
    reflexivity.
  Qed.

  #[global]
  Hint Rewrite RegisterState.set_reg_get_out using congruence : register_state.

  Lemma get_location_set_location loc wf bit regs :
    get_location (set_location loc wf bit regs) loc = bit.
  Proof.
    unfold get_location, set_location.
    rewrite set_reg_get_in, XBV.set_bit_get_in. reflexivity.
  Qed.

  Lemma get_slice_set_slice {w} (slice : Slice.t w) value regs :
    get_slice (set_slice slice value regs) slice = value.
  Proof.
    apply XBV.bitOf_ext. intros i Hi.
    unfold get_slice, set_slice.
    rewrite set_reg_get_in.
    rewrite XBV.extr_bitOf.
    - rewrite XBV.set_slice_get_in.
      + f_equal. lia.
      + lia.
    - exact Hi.
    - apply Slice.wf_width.
  Qed.

  Lemma get_location_as_slice regs loc (wf : (Location.idx loc < Var.varType (Location.var loc))%N) :
    RegisterState.get_location regs loc =
      XBV.bitOf 0 (RegisterState.get_slice regs (Slice.of_location loc wf)).
  Proof.
    unfold RegisterState.get_location, RegisterState.get_slice.
    rewrite Slice.get_lo_of_location, Slice.get_var_of_location.
    rewrite XBV.extr_bitOf by lia.
    rewrite N.add_0_r. reflexivity.
  Qed.
                          
  Definition defined_value_for (locs : LocationSet.t) (regs : RegisterState.t) :=
    forall loc, loc ∈ locs -> get_location regs loc <> X.
  
  Lemma defined_value_for_split_iff vars1 vars2 regs :
    (defined_value_for vars1 regs /\ defined_value_for vars2 regs) <->
      (defined_value_for (vars1 ∪ vars2) regs).
  Proof.
    unfold defined_value_for.
    setoid_rewrite LocationSet.union_spec.
    intuition eauto.
  Qed.

  Lemma defined_value_for_subset locs1 locs2 e :
    LocationSet.Subset locs2 locs1 ->
    defined_value_for locs1 e ->
    defined_value_for locs2 e.
  Proof. unfold LocationSet.Subset, defined_value_for. crush. Qed.

  Lemma defined_value_for_empty e :
    defined_value_for LocationSet.empty e.
  Proof. unfold defined_value_for. setoid_rewrite LocationSetFacts.empty_iff. crush. Qed.

  Ltac unpack_defined_value_for :=
    repeat match goal with
      | [ H: defined_value_for (_ ∪ _) _ |- _ ] =>
          rewrite <- defined_value_for_split_iff in H;
          destruct H
      | [ |- defined_value_for (_ ∪ _) _ ] =>
          apply defined_value_for_split_iff; split
      end.

  Definition match_on (locs : LocationSet.t) (e1 e2 : RegisterState.t) : Prop :=
    forall loc, loc ∈ locs -> get_location e1 loc = get_location e2 loc.

  Notation "rs1 =( vars )= rs2" :=
    (match_on vars rs1 rs2)
    (at level 80) : type_scope.

  Lemma match_on_subset vars1 vars2 e1 e2:
    vars1 ⊆ vars2 ->
    e1 =( vars2 )= e2 ->
    e1 =( vars1 )= e2.
  Proof. unfold match_on. crush. Qed.

  Global Instance Proper_match_on_iff :
    Proper (LocationSet.Equal ==> eq ==> eq ==> iff) match_on.
  Proof. unfold match_on. solve_proper. Qed.

  Global Instance Proper_match_on_subset :
    Proper (LocationSet.Subset --> eq ==> eq ==> Basics.impl) match_on.
  Proof. unfold match_on. solve_proper. Qed.

  Global Instance Proper_match_on_subset_flip :
    Proper (LocationSet.Subset ==> eq ==> eq ==> Basics.flip Basics.impl) match_on.
  Proof. unfold match_on. solve_proper. Qed.

  (* Global Instance DefaultRelation_variable_prop :
   *   DefaultRelation (A:=Var.t -> Prop) (pointwise_relation Var.t Basics.impl).
   * Defined. *)
  
  Global Instance Proper_defined_value_for_subset :
    Proper (LocationSet.Subset --> eq ==> Basics.impl) RegisterState.defined_value_for.
  Proof. unfold defined_value_for. solve_proper. Qed.

  Global Instance Proper_defined_value_for_subset_flip :
    Proper (LocationSet.Subset ==> eq ==> Basics.flip Basics.impl) RegisterState.defined_value_for.
  Proof. unfold defined_value_for. solve_proper. Qed.
    
  Global Instance Proper_defined_value_for_iff :
    Proper (LocationSet.Equal ==> eq ==> iff) RegisterState.defined_value_for.
  Proof. unfold defined_value_for. solve_proper. Qed.
  
  Global Instance Proper_defined_value_for_match locs :
    Proper
      (RegisterState.match_on locs ==> iff)
      (RegisterState.defined_value_for locs).
  Proof.
    unfold "_ =( _ )= _", defined_value_for.
    intros e1 e2 He.
    split; intros H loc Hloc_in.
    - insterU H. insterU He.
      rewrite <- He. exact H.
    - insterU H. insterU He.
      rewrite He. exact H.
  Qed.

  Lemma match_on_split_union vars1 vars2 regs1 regs2 :
    regs1 =( vars1 ∪ vars2 )= regs2 <->
      (regs1 =( vars1 )= regs2 /\ regs1 =( vars2 )= regs2).
  Proof.
    unfold "_ =( _ )= _".
    setoid_rewrite LocationSet.union_spec.
    intuition eauto.
  Qed.

  Lemma match_on_trans vars regs1 regs2 regs3 :
    regs1 =( vars )= regs2 ->
    regs2 =( vars )= regs3 ->
    regs1 =( vars )= regs3.
  Proof.
    unfold "_ =( _ )= _".
    intros H12 H23 var HC.
    insterU H12. insterU H23.
    crush.
  Qed.

  Lemma match_on_sym vars regs1 regs2 :
    regs1 =( vars )= regs2 ->
    regs2 =( vars )= regs1.
  Proof.
    unfold "_ =( _ )= _".
    intros H var HC.
    insterU H. crush.
  Qed.

  Lemma match_on_refl C regs :
    regs =( C )= regs.
  Proof. unfold "_ =( _ )= _". crush. Qed.

  Add Parametric Relation (locs : LocationSet.t) :
    RegisterState.t (match_on locs)
    reflexivity proved by (match_on_refl locs)
    symmetry proved by (match_on_sym locs)
    transitivity proved by (match_on_trans locs)
    as match_on_rel.

  Definition defined_match_on vars e1 e2 :=
    e1 =( vars )= e2 /\ RegisterState.defined_value_for vars e1.

  Notation "rs1 =!!( vars )!!= rs2" :=
    (defined_match_on vars rs1 rs2)
    (at level 80) : type_scope.

  Lemma defined_match_on_iff locs e1 e2 :
    e1 =!!( locs )!!= e2 <->
    forall loc, loc ∈ locs ->
      exists b, RawXBV.bit_to_bool (get_location e1 loc) = Some b
         /\ RawXBV.bit_to_bool (get_location e2 loc) = Some b.
  Proof.
    unfold defined_match_on, "_ =( _ )= _", RegisterState.defined_value_for.
    split.
    - intros [Hmatch Hdefined] var HC. insterU Hmatch. insterU Hdefined.
      rewrite <- Hmatch.
      destruct (get_location e1 var).
      + contradiction.
      + simpl. eauto.
      + simpl. eauto.
    - intro H. split.
      + intros var HC. insterU H. destruct H as [? [? ?]].
        eapply RawXBV.bit_to_bool_injective; eauto.
      + intros var HC. insterU H. destruct H as [? [? ?]].
        destruct (get_location e1 var); crush.
  Qed.

  Lemma defined_match_on_trans vars e1 e2 e3:
    e1 =!!( vars )!!= e2 ->
    e2 =!!( vars )!!= e3 ->
    e1 =!!( vars )!!= e3.
  Proof.
    unfold "_ =!!( _ )!!= _".
    intros [] [].
    split.
    - now transitivity e2.
    - eassumption.
  Qed.

  Lemma defined_match_on_sym vars e1 e2:
    e1 =!!( vars )!!= e2 ->
    e2 =!!( vars )!!= e1.
  Proof.
    unfold "_ =!!( _ )!!= _".
    intros [].
    split.
    - now symmetry.
    - now rewrite <- H.
  Qed.

  Add Parametric Relation (locs : LocationSet.t) :
    RegisterState.t (defined_match_on locs)
    symmetry proved by (defined_match_on_sym locs)
    transitivity proved by (defined_match_on_trans locs)
    as execution_defined_match_on_rel.

  Global Instance Proper_defined_match_on_Subset :
    Proper
      (LocationSet.Subset --> eq ==> eq ==> Basics.impl)
      defined_match_on.
  Proof. unfold defined_match_on. solve_proper. Qed.

  Global Instance Proper_defined_match_on_Subset_flip :
    Proper
      (LocationSet.Subset ==> eq ==> eq ==> Basics.flip Basics.impl)
      defined_match_on.
  Proof. unfold defined_match_on. solve_proper. Qed.

  Global Instance Proper_defined_match_on_match_on C:
    Proper
      (RegisterState.match_on C ==> RegisterState.match_on C ==> iff)
      (RegisterState.defined_match_on C).
  Proof. unfold defined_match_on. solve_proper. Qed.

  Definition limit_to_regs (vars : VarSet.t) (regs : RegisterState.t) : RegisterState.t :=
    fun var =>
      match dec (VarSet.In var vars) with
      | left prf => regs var
      | right prf => XBV.exes (Var.varType var)
      end.

  Notation "st // regs" := (limit_to_regs regs st) (at level 20) : verilog_scope.

  Global Instance Proper_limit_to_regs vars :
    Proper
      (RegisterState.match_on (LocationSet.of_varset vars) ==> eq)
      (RegisterState.limit_to_regs vars).
  Proof.
    repeat intro.
    unfold "//", "_ =( _ )= _" in *.
    apply functional_extensionality_dep. intro var.
    autodestruct; try reflexivity.
    apply XBV.bitOf_ext. intros bit_idx Hbit_idx.
    specialize (H (Location.Mk var bit_idx)).
    unfold RegisterState.get_location in H.
    apply H.
    apply LocationSet.of_varset_spec.
    auto.
  Qed.

  Lemma limit_to_regs_twice st regs :
    st // regs // regs = st // regs.
  Proof.
    unfold "//".
    apply functional_extensionality_dep. intros.
    autodestruct; reflexivity.
  Qed.

  Lemma limit_to_regs_empty st : st // VarSet.empty = empty.
  Proof.
    apply functional_extensionality_dep.
    unfold "//", empty.
    setoid_rewrite dec_no; [|VarSet.setdec].
    reflexivity.
  Qed.

  Lemma limit_to_regs_get_skip var var' st vars :
    var <> var' ->
    (st // (VarSet.add var vars)) var' = (st // vars) var'.
  Proof.
    unfold "//". intros Hin.
    destruct (dec (VarSet.In var' vars)).
    - rewrite dec_yes at 1 by VarSet.setdec.
      reflexivity.
    - rewrite dec_no at 1 by VarSet.setdec.
      reflexivity.
  Qed.

  Lemma limit_to_regs_get_in var st vars :
    VarSet.In var vars ->
    (st // vars) var = st var.
  Proof. unfold "//". intros Hin. autodestruct; crush. Qed.

  Lemma limit_to_regs_get_out var st vars :
    ~ VarSet.In var vars ->
    (st // vars) var = XBV.exes (Var.varType var).
  Proof. unfold "//". intros Hin. autodestruct; crush. Qed.

  Lemma limit_to_regs_set_reg_in var x st vars :
    VarSet.In var vars ->
    (RegisterState.set_reg var x st) // vars
      = RegisterState.set_reg var x (st // vars).
  Proof.
   intros.
   apply functional_extensionality_dep. intros var'.
   destruct (dec (VarSet.In var' vars)).
   - rewrite limit_to_regs_get_in by assumption.
     destruct (dec (var' = var)).
     + subst.
       rewrite ! RegisterState.set_reg_get_in.
       reflexivity.
     + rewrite ! RegisterState.set_reg_get_out by auto.
       rewrite limit_to_regs_get_in by auto.
       reflexivity.
   - rewrite limit_to_regs_get_out by assumption.
     rewrite RegisterState.set_reg_get_out by crush.
     rewrite limit_to_regs_get_out by assumption.
     reflexivity.
  Qed.

  Lemma limit_to_regs_set_reg_out var x st vars :
    ~ VarSet.In var vars ->
    (RegisterState.set_reg var x st) // vars
      = st // vars.
  Proof.
    intros.
    apply functional_extensionality_dep. intros var'.
    destruct (dec (VarSet.In var' vars)).
    - rewrite ! limit_to_regs_get_in by assumption.
      rewrite RegisterState.set_reg_get_out by crush.
      reflexivity.
    - rewrite ! limit_to_regs_get_out by assumption.
      reflexivity.
  Qed.

  Lemma set_reg_limit_remove var vars v regs :
    RegisterState.set_reg var v (regs // (VarSet.add var vars)) =
    RegisterState.set_reg var v (regs // vars).
  Proof.
     apply functional_extensionality_dep. intro var'.
     destruct (dec (var' = var)).
     - subst. rewrite ! RegisterState.set_reg_get_in.
       reflexivity.
     - rewrite ! RegisterState.set_reg_get_out by eauto.
       apply limit_to_regs_get_skip. auto.
   Qed.

  Lemma match_on_limit_to_regs_iff r1 r2 l :
    (r1 // l = r2 // l) <-> (r1 =( LocationSet.of_varset l )= r2).
  Proof.
    unfold "//", "_ =( _ )= _".
    split.
    - intros Heq loc Hloc_in.
      apply LocationSet.of_varset_spec in Hloc_in.
      destruct Hloc_in as [Hvar _].
      pose proof (f_equal (fun f => f (Location.var loc)) Heq) as Hv.
      cbn in Hv.
      rewrite (dec_yes Hvar) in Hv.
      unfold get_location. congruence.
    - intros Hmatch.
      apply functional_extensionality_dep.
      intros var.
      destruct (dec (VarSet.In var l)); [|reflexivity].
      apply XBV.bitOf_ext. intros bit_idx Hbit_idx.
      specialize (Hmatch (Location.Mk var bit_idx)).
      unfold get_location in Hmatch. cbn in Hmatch.
      apply Hmatch.
      apply LocationSet.of_varset_spec. auto.
  Qed.

  Lemma limit_to_regs_match_on r l :
    r // l =( LocationSet.of_varset l )= r.
  Proof.
    apply match_on_limit_to_regs_iff.
    apply limit_to_regs_twice.
  Qed.

  Lemma defined_value_for_limit_to_regs vars st :
    RegisterState.defined_value_for (LocationSet.of_varset vars) st ->
    RegisterState.defined_value_for (LocationSet.of_varset vars) (st // vars).
  Proof.
    unfold RegisterState.defined_value_for.
    intros H loc Hin.
    specialize (H loc Hin).
    apply LocationSet.of_varset_spec in Hin.
    destruct Hin as [Hvar _].
    unfold get_location, "//" in *.
    rewrite (dec_yes Hvar).
    assumption.
  Qed.

  Lemma match_on_Empty locs regs1 regs2 :
    LocationSet.Empty locs ->
    regs1 =( locs )= regs2.
  Proof.
    unfold "_ =( _ )= _". intros Hempty loc Hin.
    exfalso. eapply Hempty. eassumption.
  Qed.

  Lemma match_on_empty regs1 regs2 :
    regs1 =( {} )= regs2.
  Proof.
    apply match_on_Empty.
    apply LocationSet.empty_spec.
  Qed.

  (* TODO: These are introduction, not elimination rules. Rename appropriately *)

  Lemma match_on_set_reg_elim2_in C var x regs1 regs2 :
    regs1 =( C )= regs2 ->
    set_reg var x regs1 =( C )= set_reg var x regs2.
  Proof.
    unfold "_ =( _ )= _". intros Hmatch loc Hloc.
    specialize (Hmatch loc Hloc).
    unfold get_location in *.
    destruct (dec (Location.var loc = var)) as [e|n].
    - rewrite e. rewrite ! RegisterState.set_reg_get_in. reflexivity.
    - rewrite ! RegisterState.set_reg_get_out by congruence. assumption.
  Qed.

  Lemma match_on_set_reg_elim2_out C var x y regs1 regs2 :
    LocationSet.Disjoint (LocationSet.of_variable var) C ->
    regs1 =( C )= regs2 ->
    set_reg var x regs1 =( C )= set_reg var y regs2.
  Proof.
    unfold "_ =( _ )= _". intros Hdisj Hmatch loc Hloc.
    specialize (Hmatch loc Hloc).
    unfold get_location in *.
    destruct (dec (Location.var loc = var)) as [e|n].
    - assert (~ LocationSet.In loc (LocationSet.of_variable var)) as Hnotin.
      { intro Hc. eapply Hdisj. apply LocationSet.inter_spec. eauto. }
      rewrite LocationSet.of_variable_spec in Hnotin.
      assert (Var.varType var <= Location.idx loc)%N as Hoob
          by (apply N.nlt_ge; intro Hlt; apply Hnotin; auto).
      rewrite e.
      rewrite ! RegisterState.set_reg_get_in.
      rewrite ! XBV.bitOf_overflow by assumption.
      reflexivity.
    - rewrite ! RegisterState.set_reg_get_out by congruence. assumption.
  Qed.

  Lemma match_on_set_reg_elim2 var x regs1 regs2 :
    set_reg var x regs1 =( LocationSet.of_variable var )= set_reg var x regs2.
  Proof.
    unfold "_ =( _ )= _". intros loc Hloc.
    apply LocationSet.of_variable_spec in Hloc.
    destruct Hloc as [Hvar _].
    unfold get_location.
    rewrite Hvar.
    rewrite ! set_reg_get_in. reflexivity.
  Qed.

  Lemma match_on_set_reg_same var regs :
    set_reg var (regs var) regs =( LocationSet.of_variable var )= regs.
  Proof.
    intros [v bit_idx] Hloc.
    apply LocationSet.of_variable_spec in Hloc. cbn in Hloc.
    destruct Hloc as [Hvar _]. subst v.
    unfold get_location.
    rewrite set_reg_get_in. reflexivity.
  Qed.

  Lemma match_on_set_reg_elim_trans C var x regs1 regs2 :
    LocationSet.Disjoint (LocationSet.of_variable var) C ->
    regs1 =( C )= regs2 ->
    set_reg var x regs1 =( C )= regs2.
  Proof.
    unfold "_ =( _ )= _". intros Hdisj Hmatch loc Hloc.
    specialize (Hmatch loc Hloc).
    unfold get_location in *.
    destruct (dec (Location.var loc = var)) as [e|n].
    - assert (~ LocationSet.In loc (LocationSet.of_variable var)) as Hnotin.
      { intro Hc. eapply Hdisj. apply LocationSet.inter_spec. eauto. }
      rewrite LocationSet.of_variable_spec in Hnotin.
      assert (Var.varType var <= Location.idx loc)%N as Hoob
          by (apply N.nlt_ge; intro Hlt; apply Hnotin; auto).
      rewrite e.
      rewrite RegisterState.set_reg_get_in.
      rewrite ! XBV.bitOf_overflow by assumption.
      reflexivity.
    - rewrite RegisterState.set_reg_get_out by congruence. assumption.
  Qed.

  Lemma match_on_set_reg_elim C var x regs :
    LocationSet.Disjoint (LocationSet.of_variable var) C ->
    set_reg var x regs =( C )= regs.
  Proof.
    unfold "_ =( _ )= _". intros Hdisj loc Hloc.
    unfold get_location.
    destruct (dec (Location.var loc = var)) as [e|n].
    - assert (~ LocationSet.In loc (LocationSet.of_variable var)) as Hnotin.
      { intro Hc. eapply Hdisj. apply LocationSet.inter_spec. eauto. }
      rewrite LocationSet.of_variable_spec in Hnotin.
      assert (Var.varType var <= Location.idx loc)%N as Hoob
          by (apply N.nlt_ge; intro Hlt; apply Hnotin; auto).
      rewrite e.
      rewrite RegisterState.set_reg_get_in.
      rewrite ! XBV.bitOf_overflow by assumption.
      reflexivity.
    - rewrite RegisterState.set_reg_get_out by congruence. reflexivity.
  Qed.

  Lemma match_on_set_location_elim2 loc wf1 wf2 x regs1 regs2 :
    set_location loc wf1 x regs1 =( LocationSet.singleton loc )= set_location loc wf2 x regs2.
  Proof.
    unfold match_on, get_location, set_location. 
    intros loc' Hloc'.
    apply LocationSet.singleton_spec in Hloc'. unfold LocationSet.E.eq in Hloc'.
    subst loc'.
    rewrite ! set_reg_get_in.
    rewrite ! XBV.set_bit_get_in.
    reflexivity.
  Qed.

  Lemma match_on_set_location_same loc wf regs :
    set_location loc wf (get_location regs loc) regs
      =( LocationSet.singleton loc )= regs.
  Proof.
    intros loc' Hloc'.
    apply LocationSet.singleton_spec in Hloc'. unfold LocationSet.E.eq in Hloc'. subst loc'.
    unfold get_location, set_location.
    rewrite set_reg_get_in, XBV.set_bit_get_in. reflexivity.
  Qed.

  Lemma match_on_set_location_elim2_in C loc wf1 wf2 x regs1 regs2 :
    regs1 =( C )= regs2 ->
    set_location loc wf1 x regs1 =( C )= set_location loc wf2 x regs2.
  Proof.
    unfold match_on, get_location, set_location.
    intros Hmatch loc' Hloc'. specialize (Hmatch loc' Hloc').
    destruct (dec (Location.var loc' = Location.var loc)) as [e|n].
    - rewrite e in Hmatch. rewrite e, ! set_reg_get_in.
      destruct (N.eq_dec (Location.idx loc) (Location.idx loc')) as [eidx|nidx].
      + rewrite <- eidx. rewrite ! XBV.set_bit_get_in. reflexivity.
      + rewrite ! XBV.set_bit_get_out by exact nidx. exact Hmatch.
    - rewrite ! set_reg_get_out by congruence. exact Hmatch.
  Qed.

  Lemma match_on_set_location_elim C loc wf x regs :
    LocationSet.Disjoint (LocationSet.singleton loc) C ->
    set_location loc wf x regs =( C )= regs.
  Proof.
    unfold match_on, get_location, set_location.
    intros Hdisj loc' Hloc'.
    destruct (dec (Location.var loc' = Location.var loc)) as [e|n].
    - rewrite e, set_reg_get_in.
      rewrite XBV.set_bit_get_out; [reflexivity|].
      intro Hidx.
      eapply Hdisj. apply LocationSet.inter_spec. split; [|exact Hloc'].
      apply LocationSet.singleton_spec.
      destruct loc, loc'. simpl in *. subst. reflexivity.
    - rewrite set_reg_get_out by congruence. reflexivity.
  Qed.

  Lemma match_on_set_slice_elim2 {w} (slice : Slice.t w) x regs1 regs2 :
    set_slice slice x regs1 =( LocationSet.of_slice slice )= set_slice slice x regs2.
  Proof.
    unfold match_on, get_location, set_slice.
    intros loc Hloc.
    apply LocationSet.of_slice_spec in Hloc.
    unfold Slice.has_location in Hloc. destruct Hloc as [Hvar Hidx].
    rewrite <- Hvar. rewrite ! set_reg_get_in.
    replace (Location.idx loc) with
      (Slice.get_lo slice + (Location.idx loc - Slice.get_lo slice))%N by lia.
    rewrite ! XBV.set_slice_get_in by lia.
    reflexivity.
  Qed.

  Lemma match_on_set_slice_same {w} (slice : Slice.t w) regs :
    set_slice slice (get_slice regs slice) regs
      =( LocationSet.of_slice slice )= regs.
  Proof.
    intros loc Hloc.
    apply LocationSet.of_slice_spec in Hloc.
    unfold Slice.has_location in Hloc. destruct Hloc as [Hvar Hidx].
    unfold get_location, set_slice, get_slice.
    rewrite <- Hvar, set_reg_get_in.
    replace (Location.idx loc) with
      (Slice.get_lo slice + (Location.idx loc - Slice.get_lo slice))%N by lia.
    rewrite XBV.set_slice_get_in by lia.
    rewrite XBV.extr_bitOf.
    - f_equal. lia.
    - lia.
    - apply Slice.wf_width.
  Qed.

  Lemma get_slice_match {w} (slice : Slice.t w) regs1 regs2 :
    regs1 =( LocationSet.of_slice slice )= regs2 ->
    get_slice regs1 slice = get_slice regs2 slice.
  Proof.
    intros Hmatch. apply XBV.bitOf_ext. intros i Hi.
    unfold get_slice.
    rewrite ! XBV.extr_bitOf.
    - change (get_location regs1 (Location.Mk (Slice.get_var slice) (Slice.get_lo slice + i)) =
        get_location regs2 (Location.Mk (Slice.get_var slice) (Slice.get_lo slice + i))).
      apply Hmatch. apply LocationSet.of_slice_spec.
      unfold Slice.has_location. simpl. split; [reflexivity|lia].
    - exact Hi.
    - apply Slice.wf_width.
    - exact Hi.
    - apply Slice.wf_width.
  Qed.

  Global Instance Proper_get_slice {w} (slice : Slice.t w) :
    Proper (match_on (LocationSet.of_slice slice) ==> eq)
      (fun regs => get_slice regs slice).
  Proof. exact (get_slice_match slice). Qed.

  Lemma match_on_set_slice_elim2_in {w} C (slice : Slice.t w) x regs1 regs2 :
    regs1 =( C )= regs2 ->
    set_slice slice x regs1 =( C )= set_slice slice x regs2.
  Proof.
    unfold match_on, get_location, set_slice.
    intros Hmatch loc Hloc. specialize (Hmatch loc Hloc).
    destruct (dec (Location.var loc = Slice.get_var slice)) as [e|n].
    - rewrite e in Hmatch. rewrite e, ! set_reg_get_in.
      destruct (N.lt_ge_cases (Location.idx loc) (Slice.get_lo slice)).
      + rewrite ! XBV.set_slice_get_out by (left; assumption). exact Hmatch.
      + destruct (N.lt_ge_cases (Location.idx loc) (Slice.get_lo slice + w)).
        * replace (Location.idx loc) with
            (Slice.get_lo slice + (Location.idx loc - Slice.get_lo slice))%N by lia.
          rewrite ! XBV.set_slice_get_in by lia. reflexivity.
        * rewrite ! XBV.set_slice_get_out by (right; assumption). exact Hmatch.
    - rewrite ! set_reg_get_out by congruence. exact Hmatch.
  Qed.

  Lemma match_on_set_slice_elim {w} C (slice : Slice.t w) x regs :
    LocationSet.Disjoint (LocationSet.of_slice slice) C ->
    set_slice slice x regs =( C )= regs.
  Proof.
    unfold match_on, get_location, set_slice.
    intros Hdisj loc Hloc.
    destruct (dec (Location.var loc = Slice.get_var slice)) as [e|n].
    - assert (~ LocationSet.In loc (LocationSet.of_slice slice)) as Hnotin.
      { intro Hin. eapply Hdisj. apply LocationSet.inter_spec. eauto. }
      rewrite LocationSet.of_slice_spec in Hnotin.
      unfold Slice.has_location in Hnotin.
      rewrite e, set_reg_get_in.
      rewrite XBV.set_slice_get_out; [reflexivity|].
      destruct (N.lt_ge_cases (Location.idx loc) (Slice.get_lo slice)); [auto|].
      right. apply N.nlt_ge. intro Hlt. apply Hnotin.
      split; [symmetry; exact e|]. lia.
    - rewrite set_reg_get_out by congruence. reflexivity.
  Qed.

  Lemma match_on_variable r1 r2 var :
    r1 =( LocationSet.of_variable var )= r2 ->
    r1 var = r2 var.
  Proof.
    unfold RegisterState.match_on, get_location.
    intros H.
    apply XBV.bitOf_ext.
    intros idx Hidx.
    specialize (H (Location.Mk var idx)). simpl in H.
    apply H. clear H.
    apply LocationSet.of_variable_spec.
    auto.
  Qed.

  Lemma match_on_singleton r1 r2 loc :
    r1 =( LocationSet.singleton loc )= r2 ->
    XBV.bitOf (Location.idx loc) (r1 (Location.var loc)) 
      = XBV.bitOf (Location.idx loc) (r2 (Location.var loc)).
  Proof.
    intros H. apply H.
    apply LocationSet.singleton_spec.
    reflexivity.
  Qed.

  Ltac unpack_match_on :=
    repeat match goal with
      | [ H: _ =( _ ∪ _ )= _ |- _ ] =>
          apply match_on_split_union in H;
          destruct H
      | [ |- _ =( _ ∪ _ )= _ ] =>
          apply match_on_split_union; split
      | [ |- _ =( {} )= _ ] =>
          solve [apply match_on_empty]
      | [ H: _ =( {} )= _ |- _ ] =>
          clear H
      end.
End RegisterState.

Export (notations) RegisterState.

Module VerilogState.
  Record pending_assign {env} := {
    type : Verilog.type;
    target : Verilog.assign_target type;
    value : interp_type type;
  }.

  Record verilog_state {env} := Mk {
    current :> RegisterState.t;
    pending : list pending_assign;
    assertion_failed : bool;
  }.

  Definition empty {env} := {| current := RegisterState.empty; pending := []; assertion_failed := false; |}.

  Definition t {env} := verilog_state.

  Definition of_regs {env} (regs : RegisterState.t) : verilog_state :=
    {| current := regs; pending := []; assertion_failed := false; |}.

  Definition clear_pending {env} (st : verilog_state) : verilog_state := {|
    (* TODO: The goal is last-assignment-wins. I think this does it? *)
    current := fold_right (fun assign => RegisterState.set_target (target assign) (value assign)) (current st) (pending st);
    pending := [];
    assertion_failed := assertion_failed st;
  |}.

  Definition set_immediate {env type } target value st := {|
    current := @RegisterState.set_target env type target value (current st);
    pending := pending st;
    assertion_failed := assertion_failed st;
  |}.

  Definition set_pending {env type} target value (st : verilog_state) : verilog_state := {|
    current := current st;
    pending := {| type := type; target := target; value := value |} :: pending st;
    assertion_failed := assertion_failed st;
  |}.

  Definition set_assertion_failed {env} (st : verilog_state) : verilog_state := {|
    current := current st;
    pending := pending st;
    assertion_failed := true;
  |}.
End VerilogState.

Export (coercions) VerilogState.


(* TODO: Rename me *)
Module CombinationalOnly.
  Export Sort.

  Definition Process {env} := Verilog.module_item.

  Definition variable_names vars : list string :=
    map Var.varName vars.

  Equations bv_binop {w} : (BV.bitvector w -> BV.bitvector w -> BV.bitvector w) -> XBV.xbv w -> XBV.xbv w -> XBV.xbv w :=
    bv_binop f l r with XBV.to_bv l, XBV.to_bv r => {
      | Some lbv, Some rbv => XBV.from_bv (f lbv rbv)
      | _, _ => XBV.exes (XBV.size l)
      }.

  Definition bitwise_binop_raw (f : bit -> bit -> bit) (l r : RawXBV.xbv) : RawXBV.xbv :=
    map2 f l r.

  Lemma map2_size {A B C} (f : A -> B -> C) (l : list A) (r : list B) :
    length (map2 f l r) = min (length l) (length r).
  Proof.
    funelim (map2 f l r); simp map2; simpl; try crush.
  Qed.

  Definition bitwise_binop_raw_size f l r :
    RawXBV.size l = RawXBV.size r ->
    RawXBV.size (bitwise_binop_raw f l r) = RawXBV.size l.
  Proof.
    intros.
    unfold RawXBV.size, bitwise_binop_raw in *.
    rewrite map2_size.
    lia.
  Qed.

  Local Obligation Tactic := intros.

  Program Definition bitwise_binop {n} (f : bit -> bit -> bit) (l r : XBV.xbv n) : XBV.xbv n :=
    {| XBV.bv := bitwise_binop_raw f (XBV.bits l) (XBV.bits r) |}.
  Next Obligation.
    rewrite bitwise_binop_raw_size; now rewrite ! XBV.wf.
  Qed.

  Equations and_bit : bit -> bit -> bit :=
    and_bit I I := I;
    and_bit O _ := O;
    and_bit _ O := O;
    and_bit X _ := X;
    and_bit _ X := X.

  Equations or_bit : bit -> bit -> bit :=
    or_bit O O := O;
    or_bit I _ := I;
    or_bit _ I := I;
    or_bit X _ := X;
    or_bit _ X := X.

  Equations xor_bit : bit -> bit -> bit :=
    xor_bit O O := O;
    xor_bit I I := O;
    xor_bit I O := I;
    xor_bit O I := I;
    xor_bit X _ := X;
    xor_bit _ X := X.

  Equations eval_arithmeticop {n} (op : Verilog.arithmeticop) : XBV.xbv n -> XBV.xbv n -> XBV.xbv n :=
    eval_arithmeticop Verilog.ArithmeticPlus l r := bv_binop (@BV.bv_add _) l r;
    eval_arithmeticop Verilog.ArithmeticMinus l r := bv_binop (fun bvl bvr => BV.bv_add bvl (BV.bv_neg bvr)) l r;
    eval_arithmeticop Verilog.ArithmeticStar l r := bv_binop (@BV.bv_mult _) l r;
    eval_arithmeticop Verilog.ArithmeticSlash l r :=
      opt_def (XBV.exes n) (
        let* l_N := XBV.to_N l in
        let* r_N := XBV.to_N r in
        if N.eqb r_N 0%N
        then None
        else Some (XBV.from_bv (BV.of_N (l_N / r_N)%N)));
    eval_arithmeticop Verilog.ArithmeticPercent l r :=
      opt_def (XBV.exes n) (
        let* l_N := XBV.to_N l in
        let* r_N := XBV.to_N r in
        if N.eqb r_N 0%N
        then None
        else Some (XBV.from_bv (BV.of_N (N.modulo l_N r_N)%N)));
  .

  Definition of_bool {n} (b : bool) : XBV.xbv n :=
    if b then XBV.ones n else XBV.zeros n.

  Definition to_bool {n} (bv : BV.bitvector n) : bool :=
    negb (BV.is_zero bv).

  Equations eval_logicalop {n} (op : Verilog.logicalop) : XBV.xbv n -> XBV.xbv n -> XBV.xbv 1 :=
    eval_logicalop Verilog.EqualsEquals l r with XBV.to_bv l, XBV.to_bv r := {
      | Some l_bv, Some r_bv => of_bool (BV.bv_eq l_bv r_bv)
      | _, _ => XBV.exes 1
    };
    eval_logicalop Verilog.NotEquals l r with XBV.to_bv l, XBV.to_bv r := {
      | Some l_bv, Some r_bv => of_bool (negb (BV.bv_eq l_bv r_bv))
      | _, _ => XBV.exes 1
    };
    eval_logicalop Verilog.LogicalAnd l r with XBV.to_bv l, XBV.to_bv r := {
      | Some l_bv, Some r_bv => of_bool (andb (to_bool l_bv) (to_bool r_bv))
      | _, _ => XBV.exes 1
    };
    eval_logicalop Verilog.LogicalOr l r with XBV.to_bv l, XBV.to_bv r := {
      | Some l_bv, Some r_bv => of_bool (orb (to_bool l_bv) (to_bool r_bv))
      | _, _ => XBV.exes 1
    };
  .

  Equations eval_bitwiseop {n} (op : Verilog.bitwiseop) : XBV.xbv n -> XBV.xbv n -> XBV.xbv n :=
    eval_bitwiseop Verilog.BinaryBitwiseAnd l r := bitwise_binop and_bit l r;
    eval_bitwiseop Verilog.BinaryBitwiseOr l r := bitwise_binop or_bit l r;
    eval_bitwiseop Verilog.BinaryBitwiseXor l r := bitwise_binop xor_bit l r;
  .

  Equations eval_shiftop {n1 n2} (op : Verilog.shiftop) : XBV.xbv n1 -> XBV.xbv n2 -> XBV.xbv n1 :=
    eval_shiftop Verilog.BinaryShiftLeft l r with XBV.to_N r := {
      | Some shamt => XBV.shl l shamt
      | None => XBV.exes n1
      };
    eval_shiftop Verilog.BinaryShiftRight l r with XBV.to_N r := {
      | Some shamt => XBV.shr l shamt
      | None => XBV.exes n1
      };
    eval_shiftop Verilog.BinaryShiftLeftArithmetic l r with XBV.to_N r := {
      | Some shamt => XBV.shl l shamt
      | None => XBV.exes n1
      };
  .

  Equations eval_unaryop {n : positive} (op : Verilog.unaryop) (operand : XBV.xbv n) : XBV.xbv (Verilog.unaryop_result op n) :=
    eval_unaryop Verilog.UnaryPlus x := x;
    eval_unaryop Verilog.UnaryNot x := XBV.not x;
    eval_unaryop Verilog.UnaryReduceAnd x := XBV.of_bits [ XBV.fold I and_bit x ] ;
    eval_unaryop Verilog.UnaryLogicalNot x with XBV.to_bv x => {
      | Some bv with BV.is_zero bv => {
        | true => XBV.ones 1
        | false => XBV.zeros 1
      }
      | None => XBV.exes 1
    }
  .

  (* Notation rewriting a b e := (@eq_rect_r _ a _ e b _). *)
  (* Notation with_rewrite e := (eq_rect_r _ e _). *)

  Equations convert {from} (to : N) (value : XBV.xbv from) : XBV.xbv to :=
    convert to value with dec (from < to)%N := {
      | left Hlt => rew _ in XBV.concat (XBV.zeros (to - from)%N) value
      | right Hge with dec (from > to)%N => {
        | left Hgr => XBV.extr value 0 to;
        | right Hle => rew _ in value
        }
      }.
  Solve Obligations with crush.

  (* TODO: Check that ?: semantics match with standard *)
  Definition eval_conditional {w_cond w} (cond : XBV.xbv w_cond) (ifT : XBV.xbv w) (ifF : XBV.xbv w) : XBV.xbv w :=
      match XBV.to_bv cond with
      | None => XBV.exes (XBV.size ifT)
      | Some cond_bv =>
          if BV.is_zero cond_bv
          then ifF
          else ifT
      end.

  Equations
    eval_expr {env t} (regs: RegisterState.t) (e : Verilog.expression t) : interp_type t :=
    eval_expr regs (Verilog.UnaryOp op operand) :=
      let operand_val := eval_expr regs operand in
      (eval_unaryop op operand_val);
    eval_expr regs (Verilog.ArithmeticOp op lhs rhs) :=
      let lhs_val := eval_expr regs lhs in
      let rhs_val := eval_expr regs rhs in
      (eval_arithmeticop op lhs_val rhs_val);
    eval_expr regs (Verilog.LogicalOp op lhs rhs) :=
      let lhs_val := eval_expr regs lhs in
      let rhs_val := eval_expr regs rhs in
      (eval_logicalop op lhs_val rhs_val);
    eval_expr regs (Verilog.BitwiseOp op lhs rhs) :=
      let lhs_val := eval_expr regs lhs in
      let rhs_val := eval_expr regs rhs in
      (eval_bitwiseop op lhs_val rhs_val);
    eval_expr regs (Verilog.ShiftOp op lhs rhs) :=
      let lhs_val := eval_expr regs lhs in
      let rhs_val := eval_expr regs rhs in
      (eval_shiftop op lhs_val rhs_val);
    eval_expr regs (Verilog.Conditional cond tBranch fBranch) :=
      let cond_val := eval_expr regs cond in
      let tBranch_val := eval_expr regs tBranch in
      let fBranch_val := eval_expr regs fBranch in
      (eval_conditional cond_val tBranch_val fBranch_val);
    eval_expr regs (Verilog.RangeSelect (Slice.Mk vec hi lo _) _) :=
      let vec_val := regs vec in
      (XBV.extr vec_val lo (N.succ_pos (hi - lo)));
    eval_expr regs (Verilog.BitSelect vec idx _) :=
      let vec_val := regs vec in
      let idx_val := eval_expr regs idx in
      match XBV.to_N idx_val with
      | Some idx => XBV.extr vec_val idx 1
      | None => XBV.exes 1
      end;
    eval_expr regs (Verilog.Resize t expr) :=
      let val := eval_expr regs expr in
      (convert t val);
    eval_expr regs (Verilog.Concatenation e1 e2) :=
      let val1 := eval_expr regs e1 in
      let val2 := eval_expr regs e2 in
      (XBV.concat val1 val2);
    eval_expr regs (Verilog.Replication count expr) :=
      let expr_val := eval_expr regs expr in
      (XBV.replicate count expr_val);
    eval_expr regs (Verilog.IntegerLiteral _ val) := val;
    eval_expr regs (Verilog.NamedExpression var _) := regs var.

  Fixpoint statement_size {env} (stmt : Verilog.statement) : nat :=
    match stmt with
    | Verilog.If _ ifT ifF => S (statement_size ifT + statement_size ifF)
    | Verilog.Block body =>
        S (List.fold_right (fun s n => S (statement_size s + n)) 0 body)
    | _ => 1
    end%nat.

  Equations
    exec_statement {env} (st : VerilogState.t) (stmt : Verilog.statement) : VerilogState.t by wf (statement_size stmt) lt :=
    exec_statement st (Verilog.BlockingAssign target _ rhs) :=
      let rhs_val := eval_expr st rhs in
      VerilogState.set_immediate target rhs_val st ;
    exec_statement st (Verilog.NonblockingAssign target _ rhs) :=
      let rhs_val := eval_expr st rhs in
      VerilogState.set_pending target rhs_val st  ;
    exec_statement st (Verilog.If cond ifT ifF) with (XBV.to_bv (eval_expr st cond)) := {
      | None => exec_statement st ifF
      | Some val with BV.is_zero val => {
        | true => exec_statement st ifF
        | false => exec_statement st ifT
      }
    };
    exec_statement st (Verilog.Block []) := st;
    exec_statement st (Verilog.Block (hd :: tl)) :=
      exec_statement (exec_statement st hd) (Verilog.Block tl)
  .
  Solve Obligations with (intros; cbn; lia).

  Section exec_top.
    Variable init : bool.
    Equations
      exec_module_item {env} : VerilogState.t -> Verilog.module_item -> VerilogState.t :=
      exec_module_item st (Initial stmt) with init := {
        | true => exec_statement st stmt;
        | false => st;
      };
      exec_module_item st (AlwaysComb stmt) := exec_statement st stmt;
      exec_module_item st (AlwaysFF stmt) := exec_statement st stmt;
      exec_module_item st (ConcurrentAssertion expr) :=
        match XBV.to_bv (eval_expr st expr) with
        | None => VerilogState.set_assertion_failed st
        | Some bv => if BV.is_zero bv then VerilogState.set_assertion_failed st else st
        end
    .

    Equations
      exec_module_body {env} : VerilogState.t -> list Verilog.module_item -> VerilogState.t :=
      exec_module_body st [] := st;
      exec_module_body st (mi :: mis) :=
        let st' := exec_module_item st mi in
        exec_module_body st' mis;
    .

    Definition run_cycle {env}
        (body : list Verilog.module_item)
        (input_names : list Var.t)
        (input_vals : RegisterState.t)
        (st : VerilogState.t)
        : VerilogState.t :=
      VerilogState.clear_pending (exec_module_body
        (VerilogState.of_regs (fold_right
          (fun input => RegisterState.set_reg input (input_vals input))
          (VerilogState.current st) input_names))
        body).

  End exec_top.

  Inductive reachable (Pinput : RegisterState.t -> Prop) {i o} (v : vmodule i o)
      : @VerilogState.t (modEnv v) -> Prop :=
  | ReachableInitial input_vals :
      Pinput input_vals ->
      reachable Pinput v (run_cycle true (modBody v) i input_vals VerilogState.empty)
  | ReachableStep st input_vals :
      reachable Pinput v st ->
      Pinput input_vals ->
      reachable Pinput v (run_cycle false (modBody v) i input_vals st).

  Definition reachable_safe Pinput {i o} (v : vmodule i o) :=
    forall st, reachable Pinput v st ->
      VerilogState.assertion_failed st = false.
      
  Inductive reachable2 (Pinput : RegisterState.t -> Prop) {i o} (v1 v2 : vmodule i o)
      : @VerilogState.t (modEnv v1) -> @VerilogState.t (modEnv v2) -> Prop :=
  | ReachableInitial2 input_vals :
      Pinput input_vals ->
      reachable2 Pinput v1 v2
        (run_cycle true (modBody v1) i input_vals VerilogState.empty)
        (run_cycle true (modBody v2) i input_vals VerilogState.empty)
  | ReachableStep2 st1 st2 input_vals :
      reachable2 Pinput v1 v2 st1 st2 ->
      Pinput input_vals ->
      reachable2 Pinput v1 v2
        (run_cycle false (modBody v1) i input_vals st1)
        (run_cycle false (modBody v2) i input_vals st2).

  Lemma reachable2_sym Pinput {i o} (v1 v2 : vmodule i o) st1 st2 :
    reachable2 Pinput v1 v2 st1 st2 -> reachable2 Pinput v2 v1 st2 st1.
  Proof.
    intro Hreach.
    induction Hreach; constructor; assumption.
  Qed.

  Lemma reachable2_middle Pinput {i o} (v1 v2 v3 : vmodule i o) st1 st3 :
    reachable2 Pinput v1 v3 st1 st3 ->
    exists st2, reachable2 Pinput v1 v2 st1 st2 /\ reachable2 Pinput v2 v3 st2 st3.
  Proof.
    intro Hreach.
    induction Hreach as [input Hin | prev1 prev3 input Hprev [prev2 [Hleft Hright]] Hin].
    - exists (run_cycle true (modBody v2) i input VerilogState.empty). split; constructor; assumption.
    - exists (run_cycle false (modBody v2) i input prev2). split; constructor; assumption.
  Qed.

  Lemma reachable2_self_iff Pinput {i o} (v : vmodule i o) st :
    reachable2 Pinput v v st st <-> reachable Pinput v st.
  Proof.
    split; induction 1; now constructor.
  Qed.

  Section coinductive.
    CoFixpoint run_cycles {env} (sorted : list Verilog.module_item) (input_names : list Var.t)
        (is_init : bool) (st : VerilogState.t) (inputs : Streams.Stream RegisterState.t)
        : Streams.Stream VerilogState.t :=
      let next := run_cycle is_init sorted input_names (Streams.hd inputs) st in
      Streams.Cons next (run_cycles sorted input_names false next (Streams.tl inputs)).

    Definition run_vmodule {i o} (v : vmodule i o) (istream : Stream RegisterState.t) : Stream VerilogState.t :=
      run_cycles (modBody v) i true VerilogState.empty istream.

    CoInductive Always {A} (P : A -> Prop) (s : Stream A) : Prop := {
      Now : P (Streams.hd s); Later : Always P (Streams.tl s)
    }.

    Lemma by_reachability {i o} (v : vmodule i o) P Pinput :
      (forall st, reachable Pinput v st -> P st) <->
      (forall istream, Always Pinput istream -> Always P (run_vmodule v istream)).
    Proof.
      unfold run_vmodule. split.
      - intros Hstates istream Hinputs.
        assert (Hreach : reachable Pinput v
          (run_cycle true (modBody v) i (Streams.hd istream) VerilogState.empty))
          by (constructor; apply Now; assumption).
        revert istream Hinputs Hreach.
        generalize (@VerilogState.empty (modEnv v)) as st.
        generalize true as is_init.
        cofix IH. intros is_init st istream Hinputs Hreach. constructor.
        + apply Hstates. exact Hreach.
        + apply IH.
          * apply Later. assumption.
          * apply ReachableStep; [assumption | apply Now, Later; assumption].
      - intros Hstreams st Hreach.
        (* Any admissible continuation can follow the finite run reaching st. *)
        assert (Hrun : forall tail, Always Pinput tail ->
          Always P (Streams.Cons st (run_cycles (modBody v) i false st tail))).
        { induction Hreach as [input Hin | prev input Hprev IH Hin]; intros tail Htail.
          - pose proof (Hstreams (Streams.Cons input tail) ltac:(constructor; assumption)) as H.
            constructor; [apply (Now _ _ H) | apply (Later _ _ H)].
          - pose proof (IH (Streams.Cons input tail) ltac:(constructor; assumption)) as H.
            pose proof (Later _ _ H) as Hstep.
            constructor; [apply (Now _ _ Hstep) | apply (Later _ _ Hstep)]. }
        destruct Hreach as [input Hin | prev input Hprev Hin];
          pose (repeat := cofix repeat : Stream RegisterState.t := Streams.Cons input repeat);
          assert (Hrepeat : Always Pinput repeat) by (cofix IH; constructor; assumption);
          exact (Now _ _ (Hrun repeat Hrepeat)).
    Qed.

    Lemma by_reachability2 {i o} (v1 v2 : vmodule i o) P Pinput :
      (forall st1 st2, reachable2 Pinput v1 v2 st1 st2 -> P st1 st2) <->
      (forall istream, Always Pinput istream ->
        Always (fun '(st1, st2) => P st1 st2)
          (Streams.zipWith pair (run_vmodule v1 istream) (run_vmodule v2 istream))).
    Proof.
      unfold run_vmodule. split.
      - intros Hstates istream Hinputs.
        assert (Hreach : reachable2 Pinput v1 v2
          (run_cycle true (modBody v1) i (Streams.hd istream) VerilogState.empty)
          (run_cycle true (modBody v2) i (Streams.hd istream) VerilogState.empty))
          by (constructor; apply Now; assumption).
        revert istream Hinputs Hreach.
        generalize (@VerilogState.empty (modEnv v1)) as st1.
        generalize (@VerilogState.empty (modEnv v2)) as st2.
        generalize true as is_init.
        cofix IH. intros is_init st2 st1 istream Hinputs Hreach. constructor.
        + apply Hstates. exact Hreach.
        + apply IH.
          * apply Later. assumption.
          * apply ReachableStep2; [assumption | apply Now, Later; assumption].
      - intros Hstreams st1 st2 Hreach.
        assert (Hrun : forall tail, Always Pinput tail ->
          Always (fun '(s1, s2) => P s1 s2) (Streams.Cons (st1, st2)
            (Streams.zipWith pair (run_cycles (modBody v1) i false st1 tail)
                                  (run_cycles (modBody v2) i false st2 tail)))).
        { induction Hreach as [input Hin | prev1 prev2 input Hprev IH Hin]; intros tail Htail.
          - pose proof (Hstreams (Streams.Cons input tail) ltac:(constructor; assumption)) as H.
            constructor; [exact (Now _ _ H) | exact (Later _ _ H)].
          - pose proof (IH (Streams.Cons input tail) ltac:(constructor; assumption)) as H.
            pose proof (Later _ _ H) as Hstep.
            constructor; [exact (Now _ _ Hstep) | exact (Later _ _ Hstep)]. }
        destruct Hreach as [input Hin | prev1 prev2 input Hprev Hin];
          pose (repeat := cofix repeat : Stream RegisterState.t := Streams.Cons input repeat);
          assert (Hrepeat : Always Pinput repeat) by (cofix IH; constructor; assumption);
          exact (Now _ _ (Hrun repeat Hrepeat)).
    Qed.
  End coinductive.

  Equations
    eval_expr_static {env t} (e : Verilog.expression t) : option (interp_type t) :=
    eval_expr_static (Verilog.UnaryOp op operand) :=
      let* operand_val := eval_expr_static operand in
      Some (eval_unaryop op operand_val);
    eval_expr_static (Verilog.ArithmeticOp op lhs rhs) :=
      let* lhs_val := eval_expr_static lhs in
      let* rhs_val := eval_expr_static rhs in
      Some (eval_arithmeticop op lhs_val rhs_val);
    eval_expr_static (Verilog.LogicalOp op lhs rhs) :=
      let* lhs_val := eval_expr_static lhs in
      let* rhs_val := eval_expr_static rhs in
      Some (eval_logicalop op lhs_val rhs_val);
    eval_expr_static (Verilog.BitwiseOp op lhs rhs) :=
      let* lhs_val := eval_expr_static lhs in
      let* rhs_val := eval_expr_static rhs in
      Some (eval_bitwiseop op lhs_val rhs_val);
    eval_expr_static (Verilog.ShiftOp op lhs rhs) :=
      let* lhs_val := eval_expr_static lhs in
      let* rhs_val := eval_expr_static rhs in
      Some (eval_shiftop op lhs_val rhs_val);
    eval_expr_static (Verilog.Conditional cond tBranch fBranch) :=
      let* cond_val := eval_expr_static cond in
      let* tBranch_val := eval_expr_static tBranch in
      let* fBranch_val := eval_expr_static fBranch in
      Some (eval_conditional cond_val tBranch_val fBranch_val);
    eval_expr_static (Verilog.RangeSelect _) :=
      None; (* range select is always on a variable *)
    eval_expr_static (Verilog.BitSelect vec idx) :=
      None; (* bit select is always on a variable *)
    eval_expr_static (Verilog.Resize t expr) :=
      let* val := eval_expr_static expr in
      Some (convert t val);
    eval_expr_static (Verilog.Concatenation e1 e2) :=
      let* val1 := eval_expr_static e1 in
      let* val2 := eval_expr_static e2 in
      Some (XBV.concat val1 val2);
    eval_expr_static (Verilog.Replication count expr) :=
      let* expr_val := eval_expr_static expr in
      Some (XBV.replicate count expr_val);
    eval_expr_static (Verilog.IntegerLiteral _ val) := Some val ;
    eval_expr_static (Verilog.NamedExpression var) := None.

  Lemma eval_expr_static_spec {env t} regs (e : expression t) x :
    eval_expr_static e = Some x ->
    eval_expr regs e = x.
  Proof.
    revert x. induction e; intros value Heval.
    all: simp eval_expr eval_expr_static in *.
    all: monad_inv.
    all: simpl.
    all: repeat match goal with
         | [ IH : forall x, Some _ = Some _ -> eval_expr _ _ = _ |- _ ] =>
           erewrite IH by reflexivity; clear IH
         end.
    all: reflexivity.
  Qed.
End CombinationalOnly.

Section ExpressionFacts.
  Import CombinationalOnly.
  Import Nnat (Nat2N.id).

  Lemma bitwise_binop_no_exes (f_bit : bit -> bit -> bit) (f_bool : bool -> bool -> bool) :
    (forall (lb rb : bool), RawXBV.bool_to_bit (f_bool lb rb) = f_bit (RawXBV.bool_to_bit lb) (RawXBV.bool_to_bit rb)) ->
    forall n (l_bv r_bv : BV.bitvector n),
      bitwise_binop f_bit (XBV.from_bv l_bv) (XBV.from_bv r_bv) = XBV.from_bv (BV.map2 f_bool l_bv r_bv).
  Proof.
    intros * Hf *.
    apply XBV.of_bits_equal; simpl.
    destruct l_bv as [l_bv l_bv_wf].
    destruct r_bv as [r_bv r_bv_wf].
    simpl in *.
    unfold bitwise_binop_raw.
    generalize dependent n.
    generalize dependent r_bv.
    induction l_bv; simpl; simp map2; try easy.
    destruct r_bv; simpl; simp map2; try easy.
    specialize (IHl_bv r_bv).
    intros.
    simpl in *. f_equal.
    - auto.
    - unfold BVList.RAWBITVECTOR_LIST.size in *.
      eapply IHl_bv; crush.
  Qed.
  
  Lemma bitwise_and_no_exes w (l_bv r_bv : BV.bitvector w) :
      bitwise_binop and_bit (XBV.from_bv l_bv) (XBV.from_bv r_bv) =
        XBV.from_bv (BV.bv_and l_bv r_bv).
  Proof.
    rewrite bitwise_binop_no_exes with (f_bool := andb).
    - XBV.bitvector_erase. 
      f_equal.
      unfold RawBV.bv_and.
      rewrite wf0, wf, N.eqb_refl.
      reflexivity.
    - intros [] []; reflexivity.
  Qed.
  
  Lemma bitwise_or_no_exes w (l_bv r_bv : BV.bitvector w) :
      bitwise_binop or_bit (XBV.from_bv l_bv) (XBV.from_bv r_bv) =
        XBV.from_bv (BV.bv_or l_bv r_bv).
  Proof.
    rewrite bitwise_binop_no_exes with (f_bool := orb).
    - XBV.bitvector_erase. 
      f_equal.
      unfold RawBV.bv_or.
      rewrite wf0, wf, N.eqb_refl.
      reflexivity.
    - intros [] []; reflexivity.
  Qed.

  Lemma bitwise_xor_no_exes w (l_bv r_bv : BV.bitvector w) :
      bitwise_binop xor_bit (XBV.from_bv l_bv) (XBV.from_bv r_bv) =
        XBV.from_bv (BV.bv_xor l_bv r_bv).
  Proof.
    rewrite bitwise_binop_no_exes with (f_bool := xorb).
    - XBV.bitvector_erase. 
      f_equal.
      unfold RawBV.bv_xor.
      rewrite wf0, wf, N.eqb_refl.
      reflexivity.
    - intros [] []; reflexivity.
  Qed.
  
  (* These lemmas are defined here so this has to stay, but maybe the
     lemmas should also be in Bitvector.v *)
  Hint Rewrite
    bitwise_and_no_exes
    bitwise_or_no_exes
    bitwise_xor_no_exes
    : xbv.

  Lemma eval_arithmeticop_to_bv op w (lhs rhs : BV.bitvector w) :
    exists bv, XBV.to_bv (eval_arithmeticop op (XBV.from_bv lhs) (XBV.from_bv rhs)) = Some bv.
  Proof.
    destruct op.
    (* Division and modulo semantics are still undefined. *)
    4,5: admit.
    all: simp eval_arithmeticop.
    all: simp bv_binop; rewrite !XBV.xbv_bv_inverse; cbn.
    all: eexists; apply XBV.xbv_bv_inverse.
  Admitted.
  
  Lemma eval_bitwiseop_to_bv op w (lhs rhs : BV.bitvector w) :
    exists bv, XBV.to_bv (eval_bitwiseop op (XBV.from_bv lhs) (XBV.from_bv rhs)) = Some bv.
  Proof.
    destruct op.
    all: autorewrite with eval_bitwiseop xbv.
    all: eauto.
  Qed.
  
  Lemma eval_shiftop_to_bv op w1 w2 (lhs : BV.bitvector w1) (rhs : BV.bitvector w2) :
    exists bv, XBV.to_bv (eval_shiftop op (XBV.from_bv lhs) (XBV.from_bv rhs)) = Some bv.
  Proof.
    destruct op.
    all: autorewrite with eval_shiftop xbv.
    all: eauto.
  Qed.
  Lemma eval_arithmeticop_no_exes op w (lhs rhs : BV.bitvector w) :
    exists bv, eval_arithmeticop op (XBV.from_bv lhs) (XBV.from_bv rhs) = XBV.from_bv bv.
  Proof.
    edestruct eval_arithmeticop_to_bv as [bv Hbv].
    apply XBV.bv_xbv_inverse in Hbv.
    eauto.
  Qed.
  
  Lemma eval_bitwiseop_no_exes op w (lhs rhs : BV.bitvector w) :
    exists bv, eval_bitwiseop op (XBV.from_bv lhs) (XBV.from_bv rhs) = XBV.from_bv bv.
  Proof.
    edestruct eval_bitwiseop_to_bv as [bv Hbv].
    apply XBV.bv_xbv_inverse in Hbv.
    eauto.
  Qed.
  
  Lemma eval_shiftop_no_exes op w1 w2 (lhs : BV.bitvector w1) (rhs : BV.bitvector w2) :
    exists bv, eval_shiftop op (XBV.from_bv lhs) (XBV.from_bv rhs) = XBV.from_bv bv.
  Proof.
    edestruct eval_shiftop_to_bv as [bv Hbv].
    apply XBV.bv_xbv_inverse in Hbv.
    eauto.
  Qed.

  Section unaryop.
    Inductive and_reduce_bv_cases {w} : BV.bitvector w -> RawXBV.bit -> Prop :=
      | and_reduce_ones x : x = BV.ones w -> and_reduce_bv_cases x RawXBV.I
      | and_reduce_other x : x <> BV.ones w -> and_reduce_bv_cases x RawXBV.O.

    Lemma and_reduce_rec_false xbv : RawXBV.fold O and_bit xbv = O.
    Proof. induction xbv; simp and_bit; auto. Qed.

    Lemma and_reduce_bv_spec {w} (bv : BV.bitvector w) :
      and_reduce_bv_cases bv (XBV.fold I and_bit (XBV.from_bv bv)).
    Proof.
      unfold XBV.fold. XBV.bitvector_erase. subst.
      induction bv.
      all: simpl.
      - replace ({| BV.bv := []; BV.wf := eq_refl |}) with (BV.ones 0)
          by now XBV.bitvector_erase.
        apply and_reduce_ones.
        reflexivity.
      - inv IHbv; destruct a; simpl; simp and_bit.
        + rewrite <- H. constructor.
          (* TODO: Most of what happens in these cases should really be part of XBV.bitvector_erase *)
          apply BV.of_bits_equal. simpl.
          apply (f_equal (@BV.bits _)) in H1. simpl in H1.
          unfold RawBV.ones, RawBV.size in *.
          rewrite !Nat2N.id in *. simpl. now f_equal.
        + rewrite and_reduce_rec_false. constructor.
          intros contra. apply (f_equal (@BV.bits _)) in contra. simpl in contra.
          unfold RawBV.ones, RawBV.size in contra.
          rewrite Nat2N.id in contra. discriminate.
        + rewrite <- H. constructor.
          intros contra. apply H1, BV.of_bits_equal.
          apply (f_equal (@BV.bits _)) in contra. simpl in contra.
          unfold RawBV.ones, RawBV.size in *. rewrite !Nat2N.id in *.
          simpl in contra. simpl.
          unfold RawBV.ones, RawBV.size. rewrite Nat2N.id.
          now injection contra.
        + rewrite and_reduce_rec_false. constructor.
          intros contra. apply (f_equal (@BV.bits _)) in contra. simpl in contra.
          unfold RawBV.ones, RawBV.size in contra.
          rewrite Nat2N.id in contra. discriminate.
    Qed.

    Lemma eval_unop_to_bv op w (e : BV.bitvector (Npos w)) :
      exists bv, XBV.to_bv (eval_unaryop op (XBV.from_bv e)) = Some bv.
    Proof.
      funelim (eval_unaryop op (XBV.from_bv e)).
      all: autorewrite with eval_unaryop xbv in *.
      all: try discriminate; eauto; expect 1.
      - destruct (and_reduce_bv_spec e).
        + replace (XBV.of_bits [I]) with (XBV.ones 1)
            by now XBV.bitvector_erase.
          rewrite XBV.ones_to_bv. eauto.
        + replace (XBV.of_bits [O]) with (XBV.zeros 1)
            by now XBV.bitvector_erase.
          rewrite XBV.zeros_to_bv. eauto.
    Qed.
    
    Lemma eval_unop_no_exes op w (e : BV.bitvector (Npos w)) :
      exists bv, eval_unaryop op (XBV.from_bv e) = XBV.from_bv bv.
    Proof.
      edestruct eval_unop_to_bv as [bv Hbv].
      apply XBV.bv_xbv_inverse in Hbv.
      eauto.
    Qed.
  End unaryop.
  
  Lemma eval_conditional_no_exes w_cond w (cond : BV.bitvector w_cond) (ifT ifF : BV.bitvector w) :
    exists bv, eval_conditional (XBV.from_bv cond) (XBV.from_bv ifT) (XBV.from_bv ifF) = XBV.from_bv bv.
  Proof.
    unfold eval_conditional.
    rewrite XBV.xbv_bv_inverse.
    crush.
  Qed.

  Equations convert_bv {from} (to : N) (value : BV.bitvector from) : BV.bitvector to :=
    convert_bv to value with dec (from < to)%N := {
      | left Hlt => rew _ in BV.bv_concat (BV.zeros (to - from)%N) value
      | right Hge with dec (from > to)%N => {
        | left Hgr => BV.bv_extr 0 to value;
        | right Hle => rew _ in value
        }
      }.
  Next Obligation. lia. Defined.
  Next Obligation. lia. Defined.
  
  Lemma convert_no_exes w_from w_to (from : BV.bitvector w_from) :
    convert w_to (XBV.from_bv from) = XBV.from_bv (convert_bv w_to from).
  Proof.
    funelim (convert w_to (XBV.from_bv from)); clear Heqcall.
    all: try destruct_rew.
    - autorewrite with xbv.
      funelim (convert_bv (to - from + from) from0); [|lia|lia];
        clear Heqcall.
      apply XBV.of_bits_equal.
      destruct_rew.
      repeat f_equal.
      crush.
    - autorewrite with xbv.
      funelim (convert_bv to from0); [lia| |lia].
      reflexivity.
    - funelim (convert_bv from from0); [lia|lia|].
      now rewrite <- eq_rect_eq.
  Qed.

  Lemma convert_from_bv w_from w_to (from : BV.bitvector w_from) :
    exists bv : BV.bitvector w_to, XBV.to_bv (convert w_to (XBV.from_bv from)) = Some bv.
  Proof.
    funelim (convert w_to (XBV.from_bv from)).
    all: try destruct_rew; simpl.
    all: autorewrite with xbv.
    all: eauto.
  Qed.

  Inductive upper_bound_static {env w} (e : expression (Logic w)) (bound : N) : Prop :=
  | upper_bound_static_eval xbv val
    (Heval : eval_expr_static e = Some xbv)
    (Hto_N : XBV.to_N xbv = Some val)
    (Hbound : (val < bound)%N)
  | upper_bound_static_by_width
    (Hwidth : (2 ^ w < bound)%N).

  Lemma upper_bound_static_spec {env w} regs (e : expression (Logic w)) b val :
    upper_bound_static e b ->
    XBV.to_N (eval_expr regs e) = Some val ->
    (val < b)%N.
  Proof.
    intros H Heval.
    inv H.
    - erewrite eval_expr_static_spec in Heval by eassumption.
      replace val0 with val in * by congruence.
      exact Hbound.
    - transitivity (2 ^ w)%N.
      + eapply XBV.to_N_max_bound. exact Heval.
      + exact Hwidth.
  Qed.
End ExpressionFacts.

(* We duplicate the hints from above because we can't use #[global]
   inside Module *)
#[global]
Hint Rewrite
  bitwise_and_no_exes
  bitwise_or_no_exes
  bitwise_xor_no_exes
  : xbv.

#[global]
Hint Rewrite
  convert_no_exes
  using lia
  : xbv.

Module Facts.
  Import CombinationalOnly.

  Add Parametric Morphism {env} : module_body_reads
    with signature (@Permutation Verilog.module_item) ==> LocationSet.Equal
    as module_body_reads_permute.
  Proof.
    intros x y Hpermutation; induction Hpermutation; simpl in *.
    - LocationSet.setdec.
    - erewrite IHHpermutation. reflexivity.
    - LocationSet.setdec.
    - etransitivity; eassumption.
  Qed.

  Add Parametric Morphism {env} : module_body_writes_blocking
    with signature (@Permutation Verilog.module_item) ==> LocationSet.Equal
    as module_body_writes_blocking_permute.
  Proof.
    intros x y Hpermutation; induction Hpermutation; simpl in *.
    - LocationSet.setdec.
    - erewrite IHHpermutation. reflexivity.
    - LocationSet.setdec.
    - etransitivity; eassumption.
  Qed.

  Lemma eval_expr_change_regs {env} w (e : Verilog.expression w) : forall regs regs',
    regs =(Verilog.expr_reads e)= regs' ->
    eval_expr regs e = eval_expr regs' e.
  Proof.
    intros.
    funelim (eval_expr regs e).
    all: clear Heqcall.
    all: simp eval_expr expr_reads in *; simpl in *.
    all: RegisterState.unpack_match_on.
    all: repeat match goal with [ IH : forall _, _ -> eval_expr _ _ = eval_expr _ _ |- _ ] =>
           erewrite IH by eassumption; clear IH
         end.
    all: simp eval_expr; simpl; try reflexivity.
    all: expect 3.
    - change (RegisterState.get_slice regs (Slice.Mk vec hi lo wf) =
              RegisterState.get_slice regs' (Slice.Mk vec hi lo wf)).
      apply RegisterState.get_slice_match. assumption.
    - (* Literal indices read one bit; dynamic indices read the whole vector. *)
      simp eval_expr. cbv zeta.
      rewrite <- H with (regs' := regs'); cycle 1. {
        clear H.
        destruct idx.
        all: simpl in *.
        all: RegisterState.unpack_match_on.
        all: try assumption.
      }
      clear H.
      destruct (XBV.to_N (eval_expr regs idx)) eqn:Eidx; [|reflexivity].
      rename_match (regs =( _ )= regs') into Hmatch.
      dependent elimination idx.
      all: simpl in Hmatch.
      all: RegisterState.unpack_match_on.
      all: repeat apply_somewhere RegisterState.match_on_variable.
      all: try replace (regs' vec).
      all: try reflexivity.
      all: expect 1.
      simp eval_expr in Eidx.
      rewrite Eidx in Hmatch.
      apply XBV.extr_one_ext.
      destruct (N.ltb_spec n (Var.varType vec)).
      + apply RegisterState.match_on_singleton in Hmatch.
        simpl in Hmatch.
        exact Hmatch.
      + rewrite ! XBV.bitOf_overflow by lia. reflexivity.
    - apply RegisterState.match_on_variable.
      assumption.
  Qed.

  Section assign_target.
    Equations read_target {env t} (regs : RegisterState.t) (target : Verilog.assign_target t) : interp_type t :=
      read_target regs (Verilog.AssignVar var) := regs var;
      read_target regs (Verilog.AssignBit loc _) :=
        XBV.of_bits [RegisterState.get_location regs loc];
      read_target regs (Verilog.AssignSlice slice) :=
        RegisterState.get_slice regs slice;
      read_target regs (Verilog.AssignConcat lhs rhs) :=
        XBV.concat (read_target regs lhs) (read_target regs rhs).

    Lemma read_target_change_regs {env w} (target : Verilog.assign_target w) regs1 regs2 :
      regs1 =( Verilog.assign_target_writes target )= regs2 ->
      read_target regs1 target = read_target regs2 target.
    Proof.
      induction target; intros Hmatch; simp read_target; simpl in Hmatch.
      - apply RegisterState.match_on_variable. exact Hmatch.
      - pose proof (RegisterState.match_on_singleton regs1 regs2 loc Hmatch) as Hbit.
        unfold RegisterState.get_location.
        rewrite Hbit. reflexivity.
      - apply RegisterState.get_slice_match. exact Hmatch.
      - RegisterState.unpack_match_on.
        rewrite IHtarget1 by assumption.
        rewrite IHtarget2 by assumption. reflexivity.
    Qed.

    Lemma set_target_preserve {env t} target value regs l :
      LocationSet.Disjoint (Verilog.assign_target_writes target) l ->
      RegisterState.set_target (t:=t) target value regs =( l )= regs.
    Proof.
      revert value regs l.
      induction target.
      all: intros.
      all: simpl; simp set_target.
      all: simpl in H.
      - apply RegisterState.match_on_set_reg_elim.
        exact H.
      - apply RegisterState.match_on_set_location_elim.
        exact H.
      - apply RegisterState.match_on_set_slice_elim.
        exact H.
      - rewrite IHtarget1, IHtarget2 by LocationSet.setdec.
        reflexivity.
    Qed.

    Lemma set_target_match_before {env t} target value regs reference l :
      LocationSet.Disjoint (Verilog.assign_target_writes target) l ->
      RegisterState.set_target (t:=t) target value regs =( l )= reference ->
      regs =( l )= reference.
    Proof.
      intros Hdisjoint Hmatch loc Hloc.
      rewrite <- (set_target_preserve target value regs l Hdisjoint loc Hloc).
      apply Hmatch. exact Hloc.
    Qed.

    Lemma read_target_set_target {env w} (target : Verilog.assign_target w) :
      Verilog.assign_target_wf target ->
      forall regs value,
        read_target (RegisterState.set_target target value regs) target = value.
    Proof.
      intros Hwf.
      induction Hwf; intros *; simp read_target set_target; simpl.
      - apply RegisterState.set_reg_get_in.
      - rewrite RegisterState.get_location_set_location.
        apply XBV.of_bits_bitOf.
      - apply RegisterState.get_slice_set_slice.
      - rewrite IHHwf1.
        erewrite read_target_change_regs.
        2: { apply set_target_preserve. exact Hno_overlap. }
        rewrite IHHwf2.
        exact (@XBV.concat_extr (Npos w1) (Npos w2) value).
    Qed.

    Lemma set_target_from_state {env w} (target : Verilog.assign_target w) :
      Verilog.assign_target_wf target ->
      forall regs reference,
        RegisterState.set_target target (read_target reference target) regs 
          =( Verilog.assign_target_writes target )=
        reference.
    Proof.
      intros Hwf.
      induction Hwf; intros *; simp read_target set_target; simpl.
      - rewrite RegisterState.match_on_set_reg_elim2.
        apply RegisterState.match_on_set_reg_same.
      - rewrite RegisterState.match_on_set_location_elim2 with (wf2:=wf).
        apply RegisterState.match_on_set_location_same.
      - rewrite RegisterState.match_on_set_slice_elim2.
        apply RegisterState.match_on_set_slice_same.
      - change (Npos (BinPos.Pos.add w1 w2)) with (Npos w1 + Npos w2)%N.
        rewrite XBV.extr_concat_high, XBV.extr_concat_low.
        RegisterState.unpack_match_on.
        + apply IHHwf1.
        + rewrite set_target_preserve by assumption.
          apply IHHwf2.
    Qed.

    Lemma set_target_change_regs {env t} (target : Verilog.assign_target t) value regs1 regs2 :
      assign_target_wf target ->
      RegisterState.set_target target value regs1
        =( Verilog.assign_target_writes target )=
      RegisterState.set_target target value regs2.
    Proof.
      intros target_wf.
      revert value regs1 regs2.
      induction target_wf.
      all: intros.
      all: simp set_target; simpl.
      - apply RegisterState.match_on_set_reg_elim2.
      - apply RegisterState.match_on_set_location_elim2.
      - apply RegisterState.match_on_set_slice_elim2.
      - RegisterState.unpack_match_on.
        + apply IHtarget_wf1.
        + rewrite set_target_preserve by assumption.
          rewrite set_target_preserve with (target:=lhs) by assumption.
          apply IHtarget_wf2.
    Qed.

    Lemma set_target_change_preserve {env t} l (target : Verilog.assign_target t) value regs1 regs2 :
      regs1 =( l )= regs2 ->
      RegisterState.set_target target value regs1 =( l )= RegisterState.set_target target value regs2.
    Proof.
      revert value l regs1 regs2.
      induction target.
      all: intros.
      all: simp set_target.
      - apply RegisterState.match_on_set_reg_elim2_in.
        exact H.
      - apply RegisterState.match_on_set_location_elim2_in.
        exact H.
      - apply RegisterState.match_on_set_slice_elim2_in.
        exact H.
      - apply IHtarget1. apply IHtarget2. assumption.
    Qed.
  End assign_target.

  Section statement.
    Lemma exec_statement_change_preserve {env} l stmt (st1 st2 : VerilogState.t) :
      st1 =( Verilog.statement_reads stmt )= st2 ->
      st1 =( l )= st2 ->
      exec_statement st1 stmt =( l )= exec_statement st2 stmt.
    Proof.
      intros * Hmatch_reads Hmatch_other.
      funelim (exec_statement st1 stmt); simp exec_statement in *; simpl in *.
      - erewrite <- (eval_expr_change_regs _ _ st st2) by exact Hmatch_reads.
        eapply set_target_change_preserve. exact Hmatch_other.
      - exact Hmatch_other.
      - RegisterState.unpack_match_on. auto.
      - erewrite <- (eval_expr_change_regs _ _ st st2) by now RegisterState.unpack_match_on.
        rewrite Heq. simpl.
        apply H; now RegisterState.unpack_match_on.
      - erewrite <- (eval_expr_change_regs _ _ st st2) by now RegisterState.unpack_match_on.
        rewrite Heq0. simpl. rewrite Heq. simpl.
        apply H; now RegisterState.unpack_match_on.
      - erewrite <- (eval_expr_change_regs _ _ st st2) by now RegisterState.unpack_match_on.
        rewrite Heq0. simpl. rewrite Heq. simpl.
        apply H; now RegisterState.unpack_match_on.
    Qed.

    Lemma exec_statement_change_preserve_reads {env} stmt (st1 st2 : VerilogState.t) :
      st1 =( Verilog.statement_reads stmt )= st2 ->
      exec_statement st1 stmt =( Verilog.statement_reads stmt )= exec_statement st2 stmt.
    Proof. auto using exec_statement_change_preserve. Qed.

    Lemma exec_statement_preserve {env} stmt (st : VerilogState.t) l :
      LocationSet.Disjoint l (Verilog.statement_writes_blocking stmt) ->
      exec_statement st stmt =( l )= st.
    Proof.
      intros Hdisjoint.
      funelim (exec_statement st stmt); simpl in *.
      - apply set_target_preserve. LocationSet.setdec.
      - reflexivity.
      - reflexivity.
      - rewrite H0. apply H. all: LocationSet.setdec.
      - apply H. LocationSet.setdec.
      - apply H. LocationSet.setdec.
      - apply H. LocationSet.setdec.
    Qed.
  End statement.

  Section module_item.
    Lemma exec_module_item_change_preserve {env} is_init mi (st1 st2 : VerilogState.t) :
      st1 =( Verilog.module_item_reads mi )= st2 ->
      forall l, st1 =( l )= st2 ->
      exec_module_item is_init st1 mi =( l )= exec_module_item is_init st2 mi.
    Proof.
      intros Hmatch_reads l Hmatch_other.
      funelim (exec_module_item is_init st1 mi); simp exec_module_item.
      - apply exec_statement_change_preserve; assumption.
      - apply exec_statement_change_preserve; assumption.
      - autodestruct; exact Hmatch_other.
      - apply exec_statement_change_preserve; assumption.
    Qed.

    Lemma exec_module_item_change_preserve_reads {env} is_init mi (st1 st2 : VerilogState.t) :
      st1 =( Verilog.module_item_reads mi )= st2 ->
      exec_module_item is_init st1 mi =( Verilog.module_item_reads mi )= exec_module_item is_init st2 mi.
    Proof. auto using exec_module_item_change_preserve. Qed.

    Lemma exec_module_item_preserve {env} is_init mi (st : VerilogState.t) l :
      LocationSet.Disjoint l (Verilog.module_item_writes_blocking mi) ->
      exec_module_item is_init st mi =( l )= st.
    Proof.
      intros Hdisjoint.
      funelim (exec_module_item is_init st mi).
      - apply exec_statement_preserve. eassumption.
      - apply exec_statement_preserve. eassumption.
      - autodestruct; reflexivity.
      - apply exec_statement_preserve. eassumption.
      - reflexivity.
    Qed.
  End module_item.

  Section module_body.
    Lemma exec_module_body_change_preserve {env} is_init body (st1 st2 : VerilogState.t) :
      st1 =( Verilog.module_body_reads body )= st2 ->
      forall l, st1 =( l )= st2 ->
      exec_module_body is_init st1 body =( l )= exec_module_body is_init st2 body.
    Proof.
      intros * Hmatch_reads l Hmatch_other.
      funelim (exec_module_body is_init st1 body).
      all: simp exec_module_body in *; expect 1.
      simpl in *. RegisterState.unpack_match_on.
      eauto using exec_module_item_change_preserve.
    Qed.

    Lemma exec_module_body_change_preserve_reads {env} is_init body (st1 st2 : VerilogState.t) :
      st1 =( Verilog.module_body_reads body )= st2 ->
      exec_module_body is_init st1 body =( Verilog.module_body_reads body )= exec_module_body is_init st2 body.
    Proof. auto using exec_module_body_change_preserve. Qed.

    Lemma exec_module_body_preserve {env} is_init body (st : VerilogState.t) l :
      LocationSet.Disjoint l (module_body_writes_blocking body) ->
      exec_module_body is_init st body =( l )= st.
    Proof.
      intros Hdisjoint.
      funelim (exec_module_body is_init st body); simpl in *.
      - reflexivity.
      - rewrite H by LocationSet.setdec.
        apply exec_module_item_preserve. LocationSet.setdec.
    Qed.
  End module_body.

  Lemma set_reg_swap var1 var2 x1 x2 regs :
    var1 <> var2 ->
    RegisterState.set_reg var1 x1 (RegisterState.set_reg var2 x2 regs) =
      RegisterState.set_reg var2 x2 (RegisterState.set_reg var1 x1 regs).
  Proof.
    intro Hneq.
    apply functional_extensionality_dep. intro var.
    destruct (dec (var = var1)), (dec (var = var2)); subst;
      autorewrite with register_state; trivial.
  Qed.
End Facts.

Module DefinedEquivalence.
  Import CombinationalOnly.

  Declare Scope verilog.
  Local Open Scope verilog.

  Definition clean_module {i o} (v : vmodule i o) := forall st,
    reachable (RegisterState.defined_value_for (LocationSet.of_varset (VarSet.of_list i))) v st ->
    RegisterState.defined_value_for (module_locations v) st.

  Definition defined_equivalence {i o} (v1 v2 : Verilog.vmodule i o) : Prop := forall (st1 : @VerilogState.t (modEnv v1)) (st2 : @VerilogState.t (modEnv v2)),
    reachable2 (RegisterState.defined_value_for (LocationSet.of_varset (VarSet.of_list i))) v1 v2 st1 st2 ->
    st1 =( LocationSet.of_varset (VarSet.of_list o) )= st2.

  Infix "~~" := defined_equivalence (at level 20) : verilog_scope.

  Lemma defined_equivalence_sym {i o} (v1 v2 : vmodule i o):
    v1 ~~ v2 ->
    v2 ~~ v1.
  Proof.
    unfold "~~". intros H * Hreachable.
    symmetry. apply H. apply reachable2_sym. exact Hreachable.
  Qed.

  Lemma defined_equivalence_trans {i o} (v1 v2 v3 : vmodule i o):
    v1 ~~ v2 -> v2 ~~ v3 -> v1 ~~ v3.
  Proof.
    intros H12 H23 st1 st3 Hreach.
    destruct (reachable2_middle _ _ v2 _ _ _ Hreach) as [st2 [Hleft Hright]].
    transitivity (VerilogState.current st2).
    - exact (H12 st1 st2 Hleft).
    - exact (H23 st2 st3 Hright).
  Qed.

  Lemma defined_equivalence_refl {i o} (v : vmodule i o) : v ~~ v.
  Proof.
    intros st st' Hreachable2.
    enough (st = st') by (subst; reflexivity).
    induction Hreachable2; subst; reflexivity.
  Qed.

  Add Parametric Relation {i o} :
    (Verilog.vmodule i o) defined_equivalence
    reflexivity proved by defined_equivalence_refl
    symmetry proved by defined_equivalence_sym
    transitivity proved by defined_equivalence_trans
    as defined_equivalence_rel.
End DefinedEquivalence.

Module ExactEquivalence.
  Import CombinationalOnly.

  Declare Scope verilog.
  Local Open Scope verilog.

  Definition exact_equivalence {i o} (v1 v2 : Verilog.vmodule i o) : Prop :=
    forall st1 st2, reachable2 (fun _ => True) v1 v2 st1 st2 ->
      st1 =( LocationSet.of_varset (VarSet.of_list o) )= st2.

  Infix "~~~" := exact_equivalence (at level 20) : verilog_scope.

  Lemma exact_equivalence_sym {i o} (v1 v2 : vmodule i o) :
    v1 ~~~ v2 -> v2 ~~~ v1.
  Proof.
    intros H st2 st1 Hreach. symmetry. apply H, reachable2_sym, Hreach.
  Qed.

  Lemma exact_equivalence_trans {i o} (v1 v2 v3 : vmodule i o) :
    v1 ~~~ v2 -> v2 ~~~ v3 -> v1 ~~~ v3.
  Proof.
    intros H12 H23 st1 st3 Hreach.
    destruct (reachable2_middle _ _ v2 _ _ _ Hreach) as [st2 [Hleft Hright]].
    transitivity (VerilogState.current st2).
    - exact (H12 st1 st2 Hleft).
    - exact (H23 st2 st3 Hright).
  Qed.

  Lemma exact_equivalence_refl {i o} (v : vmodule i o) : v ~~~ v.
  Proof.
    intros st st' Hreach. enough (st = st') by (subst; reflexivity).
    induction Hreach; subst; reflexivity.
  Qed.

  Add Parametric Relation {i o} :
    (Verilog.vmodule i o) exact_equivalence
    reflexivity proved by exact_equivalence_refl
    symmetry proved by exact_equivalence_sym
    transitivity proved by exact_equivalence_trans
    as exact_equivalence_rel.

  (* TODO: This requires preserving all registers.
     Works for some passes, not for DropUnused *)
  Lemma exact_by_output_equality {i o} (v1 v2 : vmodule i o) :
    (forall init regs,
      VerilogState.current (VerilogState.clear_pending
        (exec_module_body init (VerilogState.of_regs regs) (modBody v1))) =
      VerilogState.current (VerilogState.clear_pending
        (exec_module_body init (VerilogState.of_regs regs) (modBody v2)))) ->
    v1 ~~~ v2.
  Proof.
    intros Hbody st1 st2 Hreach.
    enough (VerilogState.current st1 = VerilogState.current st2) as Heq
      by (rewrite Heq; reflexivity).
    induction Hreach as [input _ | prev1 prev2 input Hprev IH _].
    - apply Hbody.
    - unfold run_cycle. rewrite IH. apply Hbody.
  Qed.
  Check exact_by_output_equality.

  Lemma equal_exact_equivalence {i o} (v1 v2 : vmodule i o) :
    (forall istream, Streams.map VerilogState.current (run_vmodule v1 istream) =
                     Streams.map VerilogState.current (run_vmodule v2 istream)) ->
    v1 ~~~ v2.
  Proof.
    intros Hequal. unfold exact_equivalence. apply (proj2 (by_reachability2 v1 v2 _ _)).
    intros istream _.
    specialize (Hequal istream). revert Hequal.
    generalize (run_vmodule v1 istream), (run_vmodule v2 istream).
    cofix IH. intros [st1 left] [st2 right] Hequal. constructor.
    - apply (f_equal (@Streams.hd _)) in Hequal. cbn in Hequal |- *.
      rewrite Hequal. reflexivity.
    - apply IH. exact (f_equal (@Streams.tl _) Hequal).
  Qed.

  Import DefinedEquivalence.

  Lemma exact_equivalence_defined_equivalence {i o} (v1 v2 : vmodule i o) :
    v1 ~~~ v2 -> v1 ~~ v2.
  Proof.
    intros H st1 st2 Hreach. apply H. induction Hreach; constructor; auto.
  Qed.

  (* a ~~~ b -> b ~~ c -> a ~~ c *)
  Global Instance Proper_defined_equivalence_exact_equivalence {i o} :
    Proper
      (@exact_equivalence i o ==> @exact_equivalence i o ==> iff)
      (defined_equivalence).
  Proof.
    intros a b Hab c d Hcd.
    apply exact_equivalence_defined_equivalence in Hab, Hcd.
    now rewrite Hab, Hcd.
  Qed.
End ExactEquivalence.
