From Stdlib Require Import BinNat.
From Stdlib Require Extraction.
From Stdlib Require Import ZArith.
From Stdlib Require Import String.
From Stdlib Require Import Ascii.
From Stdlib Require Import Psatz.
From Stdlib Require Import List.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Basics.
From Stdlib Require Import Classical.
From Stdlib Require Import Morphisms.
From Stdlib Require Import Setoid.
From Stdlib Require Import Relations.Relation_Operators.
From Stdlib Require Import Relations.Operators_Properties.
From Stdlib Require Import Sorting.Permutation.

From Equations Require Import Equations.

From ExtLib Require Import Programming.Show.
From ExtLib Require Import Structures.Traversable.
From ExtLib Require Import Structures.Functor.
From ExtLib Require Import Structures.Monads.
From ExtLib Require Import Structures.MonadExc.
From ExtLib Require Import Data.Monads.OptionMonad.

From vera Require Import Common.
From vera Require Import Tactics.
From vera Require Import Decidable.
From vera Require Btor2.
Import (notations) Btor2.
Module ABtor2 := Btor2.Abstract.
From vera Require Import Bitvector.
From vera Require SMTLib.

Import ListNotations.
Import MonadLetNotation.
Import SigTNotations.
Import EqNotations.
Local Open Scope monad_scope.
Local Open Scope program_scope.
Local Open Scope btor_scope.

#[local] Coercion Npos : positive >-> N.

Implicit Types (env : Btor2.environment).

Arguments N.add _ _ : simpl never.
Arguments N.sub _ _ : simpl never.

Definition transfer_sort (s : Btor2.Sort.t) : SMTLib.sort :=
  match s with
  | Btor2.Sort.BitVec w => SMTLib.Sort_BitVec w
  end.

Section expressions.
  Variable transfer_name : string -> string.

  Definition transfer_ref {env s} (r : Btor2.Ref.t s) : SMTLib.const_sym :=
    SMTLib.MkConstSym (transfer_name (Btor2.Ref.refName r)) (transfer_sort s).

  Fixpoint transfer_expr {env s} (e : ABtor2.expr s) : SMTLib.term (transfer_sort s) :=
    match e in ABtor2.expr t return SMTLib.term (transfer_sort t) with
    | ABtor2.ExprRef r => SMTLib.Term_Const (transfer_ref r)
    | ABtor2.Constant bv => SMTLib.Term_BVLit _ bv
    | ABtor2.Eq lhs rhs => SMTLib.bool_to_bv (SMTLib.Term_Eq (transfer_expr lhs) (transfer_expr rhs))
    | ABtor2.NEq lhs rhs => SMTLib.bool_to_bv (SMTLib.Term_Not (SMTLib.Term_Eq (transfer_expr lhs) (transfer_expr rhs)))
    | ABtor2.Iff lhs rhs => SMTLib.bool_to_bv (SMTLib.Term_Eq (transfer_expr lhs) (transfer_expr rhs))
    | ABtor2.Implies lhs rhs => SMTLib.bool_to_bv (SMTLib.Term_Or (SMTLib.is_zero (transfer_expr lhs)) (SMTLib.is_one (transfer_expr rhs)))
    | ABtor2.UnsignedLt lhs rhs => SMTLib.bool_to_bv (SMTLib.Term_BVUlt (transfer_expr lhs) (transfer_expr rhs))
    | ABtor2.UnsignedGt lhs rhs => SMTLib.bool_to_bv (SMTLib.Term_BVUlt (transfer_expr rhs) (transfer_expr lhs))
    | ABtor2.UnsignedLtE lhs rhs => SMTLib.bool_to_bv (SMTLib.Term_Not (SMTLib.Term_BVUlt (transfer_expr rhs) (transfer_expr lhs)))
    | ABtor2.UnsignedGtE lhs rhs => SMTLib.bool_to_bv (SMTLib.Term_Not (SMTLib.Term_BVUlt (transfer_expr lhs) (transfer_expr rhs)))
    | ABtor2.Add lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVAdd (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.Sub lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVAdd
        (transfer_expr lhs) (SMTLib.Term_BVUnaryOp SMTLib.BVNeg (transfer_expr rhs))
    | ABtor2.Mul lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVMul (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.UnsignedDiv lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVUDiv (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.UnsignedRem lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVURem (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.And lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVAnd (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.Or lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVOr (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.XOr lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVXor (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.NAnd lhs rhs => SMTLib.Term_BVUnaryOp SMTLib.BVNot
        (SMTLib.Term_BVBinOp SMTLib.BVAnd (transfer_expr lhs) (transfer_expr rhs))
    | ABtor2.NOr lhs rhs => SMTLib.Term_BVUnaryOp SMTLib.BVNot
        (SMTLib.Term_BVBinOp SMTLib.BVOr (transfer_expr lhs) (transfer_expr rhs))
    | ABtor2.XNor lhs rhs => SMTLib.Term_BVUnaryOp SMTLib.BVNot
        (SMTLib.Term_BVBinOp SMTLib.BVXor (transfer_expr lhs) (transfer_expr rhs))
    | ABtor2.Sll lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVShl (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.Srl lhs rhs => SMTLib.Term_BVBinOp SMTLib.BVShr (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.Concat lhs rhs => SMTLib.Term_BVConcat (transfer_expr lhs) (transfer_expr rhs)
    | ABtor2.ITE cond ifT ifF => SMTLib.Term_ITE
        (SMTLib.is_one (transfer_expr cond)) (transfer_expr ifT) (transfer_expr ifF)
    | ABtor2.Slice hi lo wf e =>
      SMTLib.Term_BVExtract hi lo (proj1 wf) (transfer_expr e)
    | ABtor2.Neg e => SMTLib.Term_BVUnaryOp SMTLib.BVNeg (transfer_expr e)
    | ABtor2.Not e => SMTLib.Term_BVUnaryOp SMTLib.BVNot (transfer_expr e)
    | @ABtor2.Inc _ n e => SMTLib.Term_BVBinOp SMTLib.BVAdd
        (transfer_expr e) (SMTLib.Term_BVLit _ (BV.of_N 1))
    | @ABtor2.Dec _ n e => SMTLib.Term_BVBinOp SMTLib.BVAdd
        (transfer_expr e) (SMTLib.Term_BVLit _ (BV.bv_neg (BV.of_N 1)))
    | @ABtor2.RedAnd _ n e => SMTLib.bool_to_bv
        (SMTLib.Term_Eq (transfer_expr e) (SMTLib.Term_BVLit _ (BV.ones n)))
    | @ABtor2.RedOr _ n e => SMTLib.bool_to_bv
        (SMTLib.Term_Not (SMTLib.Term_Eq (transfer_expr e) (SMTLib.Term_BVLit _ (BV.zeros n))))
    | @ABtor2.UnsignedExtend _ m w e =>
        SMTLib.Term_BVConcat (SMTLib.Term_BVLit _ (BV.zeros (Npos w))) (transfer_expr e)
    end.
  
  Definition transfer_combinational {env} (var : ABtor2.operatorVar) : SMTLib.term SMTLib.Sort_Bool :=
    SMTLib.Term_Eq
      (SMTLib.Term_Const (transfer_ref (ABtor2.operatorRef var)))
      (transfer_expr (ABtor2.operatorExpr var)).
  
  Definition transfer_prop {env} (prop : ABtor2.expr (Btor2.Sort.BitVec 1)) : SMTLib.term SMTLib.Sort_Bool :=
    SMTLib.is_zero (transfer_expr prop).

  Definition transfer_props_hold {env} (props : list (ABtor2.expr (Btor2.Sort.BitVec 1))) : SMTLib.query :=
    map transfer_prop props.

  Definition transfer_props_violated {env} (props : list (ABtor2.expr (Btor2.Sort.BitVec 1))) : SMTLib.query :=
    [ SMTLib.Term_Not (SMTLib.and_all (map transfer_prop props)) ].

  Definition transfer_state_inits {env} : list ABtor2.stateVar -> SMTLib.query :=
    map_opt (fun var =>
      match ABtor2.stateInit var with
      | Some e => Some (SMTLib.Term_Eq
        (SMTLib.Term_Const (transfer_ref (ABtor2.stateRef var)))
        (transfer_expr e)) 
      | None => None
      end).
End expressions.

Section state_relation.
  Variable transfer_name_current : string -> string.
  Variable transfer_name_next : string -> string.

  Definition transfer_state_nexts {env} : list ABtor2.stateVar -> SMTLib.query :=
    map_opt (fun var =>
      match ABtor2.stateNext var with
      | Some e => Some (SMTLib.Term_Eq
        (SMTLib.Term_Const (transfer_ref transfer_name_next (ABtor2.stateRef var)))
        (transfer_expr transfer_name_current e)) 
      | None => None
      end).
End state_relation.

Module Tag.
  Inductive tag := Current | Next.

  Definition t := tag.

  Definition tag_name (tag : t) (name : string) : string :=
    ((match tag with Current => "c" | Next => "n" end) ++ "__" ++ name)%string.

  Definition untag_name (t : tag) (name : string) : option string :=
    match t with
    | Tag.Current =>
      match name with
      | String "c" (String "_" (String "_" original)) => Some original
      | _ => None
      end
    | Tag.Next =>
      match name with
      | String "n" (String "_" (String "_" original)) => Some original
      | _ => None
      end
    end.

  Definition split_name (name : string) : option (tag * string) :=
    match name with
    | String "c" (String "_" (String "_" original)) => Some (Tag.Current, original)
    | String "n" (String "_" (String "_" original)) => Some (Tag.Next, original)
    | _ => None
    end.

  Lemma untag_tag_name t s : untag_name t (tag_name t s) = Some s.
  Proof. destruct t; reflexivity. Qed.

  Lemma split_tag_name t s : split_name (tag_name t s) = Some (t, s).
  Proof. destruct t; reflexivity. Qed.

  Lemma tag_name_injective_tag t t' n n' :
    tag_name t n = tag_name t' n' -> t = t'.
  Proof.
    intros H.
    destruct t, t'.
    all: reflexivity || discriminate.
  Qed.

  Lemma tag_name_injective_name t t' n n' :
    tag_name t n = tag_name t' n' -> n = n'.
  Proof.
    intros H.
    destruct t, t'.
    all: cbn in H.
    all: inv H.
    all: reflexivity.
  Qed.

  Lemma tag_untag_name t n n' :
    untag_name t n = Some n' -> tag_name t n' = n.
  Proof.
    unfold untag_name.
    intros H. autodestruct; reflexivity.
  Qed.

  Lemma tag_untag_name_none t n n' :
    untag_name t n = None -> tag_name t n' <> n.
  Proof.
    intros H contra.
    subst.
    rewrite untag_tag_name in H.
    discriminate.
  Qed.

  Definition select {A} (current next : A) (t : tag) :=
    match t with
    | Current => current
    | Next => next
    end.

  Opaque tag_name untag_name split_tag_name.
End Tag.

Module NameMap.
  Module Tag.
    Variant tag := Original | Certificate.

    Definition t := tag.

    Definition tag_name (side : t) (name : string) : string :=
      ((match side with Original => "orig__" | Certificate => "cert__" end) ++ name)%string.

    Definition split_name (name : string) : option (t * string) :=
      match name with
      | String "o" (String "r" (String "i" (String "g" (String "_" (String "_" raw))))) =>
          Some (Original, raw)
      | String "c" (String "e" (String "r" (String "t" (String "_" (String "_" raw))))) =>
          Some (Certificate, raw)
      | _ => None
      end.

    Lemma split_tag_name side name : split_name (tag_name side name) = Some (side, name).
    Proof. destruct side; reflexivity. Qed.

    Definition select {A} (orig cert : A) (t : tag) :=
      match t with
      | Original => orig
      | Certificate => cert
      end.

    Opaque tag_name split_tag_name.
  End Tag.

  Record namemap {b1 b2} := {
    pairs : list (Btor2.name * Btor2.name);
    env_wf : forall n1 n2, In (n1, n2) pairs -> {s | ABtor2.btorEnv b1 n1 = Some s /\ ABtor2.btorEnv b2 n2 = Some s};
    unique_orig : forall n1 n1' n2, In (n1, n2) pairs -> In (n1', n2) pairs -> n1' = n1;
    unique_cert : forall n1 n2 n2', In (n1, n2) pairs -> In (n1, n2') pairs -> n2' = n2;
    no_operators_left : forall n1 n2, In (n1, n2) pairs -> ~ In n1 (map ABtor2.operatorName (ABtor2.btorOperators b1));
    no_operators_right : forall n1 n2, In (n1, n2) pairs -> ~ In n2 (map ABtor2.operatorName (ABtor2.btorOperators b2))
  }.

  Arguments namemap : clear implicits.

  Definition t := namemap.

  Definition tag {b1 b2} (m : namemap b1 b2) (s : Tag.t) (n : Btor2.name) : Btor2.name :=
    match s with
    | Tag.Original => Tag.tag_name Tag.Original n
    | Tag.Certificate =>
      match List.find (fun '(n1, n2) => String.eqb n n2) (pairs m) with
      | Some (n1, n2) => Tag.tag_name Tag.Original n1
      | None => Tag.tag_name Tag.Certificate n
      end
    end.

  Lemma split_tag_orig {b1 b2} (m : namemap b1 b2) n :
    Tag.split_name (tag m Tag.Original n) = Some (Tag.Original, n).
  Proof. apply Tag.split_tag_name. Qed.

  Lemma split_tag_cert {b1 b2} (m : namemap b1 b2) cert :
    let decoded := Tag.split_name (tag m Tag.Certificate cert) in
    decoded = Some (Tag.Certificate, cert) \/
    exists orig, In (orig, cert) (pairs m) /\ decoded = Some (Tag.Original, orig).
  Proof.
    cbn zeta. unfold tag.
    destruct (find (fun '(_, dst) => (cert =? dst)%string) (pairs m)) as [[orig dst]|] eqn:Hfind;
      rewrite Tag.split_tag_name.
    - apply find_some in Hfind as [Hin Hdst]. apply String.eqb_eq in Hdst. subst dst.
      right. exists orig. auto.
    - now left.
  Qed.

  Lemma name_in_congruent {b1 b2} n1 n2 (m : namemap b1 b2) :
    In (n1, n2) (pairs m) -> tag m Tag.Original n1 = tag m Tag.Certificate n2.
  Proof.
    intros Hin. unfold tag.
    destruct (find (fun '(_, dst) => (n2 =? dst)%string) (pairs m)) as [[src dst]|] eqn:Hcert.
    2: { apply find_none with (x := (n1, n2)) in Hcert;
         [now rewrite String.eqb_refl in Hcert | exact Hin]. }
    apply find_some in Hcert as [Hpair Hdst]. apply String.eqb_eq in Hdst. subst dst.
    f_equal. eapply (unique_orig m). all: eassumption.
  Qed.

  Lemma name_not_in_congruent {b1 b2} n1 n2 (m : namemap b1 b2) :
    ~ In (n1, n2) (pairs m) -> tag m Tag.Original n1 <> tag m Tag.Certificate n2.
  Proof.
    intros Habsent Heq. apply Habsent. unfold tag in Heq.
    destruct (find (fun '(_, dst) => (n2 =? dst)%string) (pairs m))
      as [[src dst]|] eqn:Hcert; try discriminate.
    apply find_some in Hcert as [Hin Hdst]. apply String.eqb_eq in Hdst.
    inv Heq. exact Hin.
  Qed.

  Import CommonNotations.

  Definition refs_of_names {b1 b2} (m : namemap b1 b2) n1 n2 (common : In (n1, n2) (pairs m))
    : {s & (@Btor2.Ref.t (ABtor2.btorEnv b1) s * @Btor2.Ref.t (ABtor2.btorEnv b2) s)} :=
    let '({! s | conj Henv1 Henv2 }) := env_wf m n1 n2 common in
    (s; (Btor2.Ref.Mk _ _ n1 Henv1, Btor2.Ref.Mk _ _ n2 Henv2)).

  #[global]
  Opaque tag.

  Definition has_origb {b1 b2} (m : namemap b1 b2) n : bool :=
    existsb (fun '(n', _) => String.eqb n' n) (pairs m).

  Definition has_certb {b1 b2} (m : namemap b1 b2) n : bool :=
    existsb (fun '(_, n') => String.eqb n' n) (pairs m).
End NameMap.

(* Look for a bad permitted initial state *)
Definition query_init_state_bad (b : ABtor2.btor) : SMTLib.query :=
  let n := id in
  transfer_state_inits n (ABtor2.btorStates b) ++
  map (transfer_combinational n) (ABtor2.btorOperators b) ++
  transfer_props_violated n (ABtor2.btorProperties b) .

(* Look for a transition from a good state to a bad state *)
Definition query_inductive_violation (b : ABtor2.btor) : SMTLib.query :=
  let n_current := Tag.tag_name Tag.Current in
  let n_next    := Tag.tag_name Tag.Next in
  map (transfer_combinational n_current) (ABtor2.btorOperators b) ++
  map (transfer_combinational n_next) (ABtor2.btorOperators b) ++
  transfer_state_nexts n_current n_next (ABtor2.btorStates b) ++
  transfer_props_hold n_current (ABtor2.btorProperties b) ++
  transfer_props_violated n_next (ABtor2.btorProperties b).

Definition query_refines_property (orig cert : ABtor2.btor) (m : NameMap.t orig cert) :=
  let n_orig := NameMap.tag m NameMap.Tag.Original    in
  let n_cert := NameMap.tag m NameMap.Tag.Certificate in
  map (transfer_combinational n_orig) (ABtor2.btorOperators orig) ++ 
  map (transfer_combinational n_cert) (ABtor2.btorOperators cert) ++ 
  transfer_props_hold n_cert (ABtor2.btorProperties cert) ++
  transfer_props_violated n_orig (ABtor2.btorProperties orig).

Definition is_common_state {orig cert} (m : NameMap.t orig cert) (st : @ABtor2.stateVar (ABtor2.btorEnv cert)) :=
  NameMap.has_certb m (ABtor2.stateName st).

Definition query_refines_reset (orig cert : ABtor2.btor) (m : NameMap.t orig cert) :=
  let n_orig := NameMap.tag m NameMap.Tag.Original    in
  let n_cert := NameMap.tag m NameMap.Tag.Certificate in
  map (transfer_combinational n_orig) (ABtor2.btorOperators orig) ++
  transfer_state_inits n_orig (ABtor2.btorStates orig) ++
  map (transfer_combinational n_cert) (ABtor2.btorOperators cert) ++
  [ SMTLib.Term_Not (SMTLib.and_all (transfer_state_inits n_cert
    (filter (is_common_state m) (ABtor2.btorStates cert))))
  ].

Definition query_refines_transition (orig cert : ABtor2.btor) (m : NameMap.t orig cert) :=
  let n_orig_current n := Tag.tag_name Tag.Current (NameMap.tag m NameMap.Tag.Original    n) in
  let n_orig_next n    := Tag.tag_name Tag.Next    (NameMap.tag m NameMap.Tag.Original    n) in
  let n_cert_current n := Tag.tag_name Tag.Current (NameMap.tag m NameMap.Tag.Certificate n) in
  let n_cert_next n    := Tag.tag_name Tag.Next    (NameMap.tag m NameMap.Tag.Certificate n) in
  map (transfer_combinational n_orig_current            ) (ABtor2.btorOperators orig) ++
  map (transfer_combinational n_orig_next               ) (ABtor2.btorOperators orig) ++
       transfer_state_nexts   n_orig_current n_orig_next  (ABtor2.btorStates    orig) ++
  map (transfer_combinational n_cert_current            ) (ABtor2.btorOperators cert) ++
  map (transfer_combinational n_cert_next               ) (ABtor2.btorOperators cert) ++
  [ SMTLib.Term_Not (SMTLib.and_all (
       transfer_state_nexts   n_cert_current n_cert_next
       (filter (is_common_state m) (ABtor2.btorStates cert))
  ))].

Section construct_name_map.
  Let declaration_names (b : ABtor2.btor) :=
    let is_input := fun st =>
      match ABtor2.stateInit st, ABtor2.stateNext st with
      | None, None => true
      | _, _ => false
      end in
    let '(inputs, states) := List.partition is_input (ABtor2.btorStates b) in
    (map ABtor2.stateName inputs, map ABtor2.stateName states).

  Let partition_permutation {A} (f : A -> bool) xs :
    let '(yes, no) := partition f xs in Permutation xs (yes ++ no).
  Proof.
    induction xs as [|x xs IH]; cbn; [constructor|].
    destruct (partition f xs) as [yes no]. destruct (f x); cbn.
    - now apply perm_skip.
    - etransitivity; [now apply perm_skip, IH|apply Permutation_middle].
  Qed.

  Let declaration_names_wf b inputs states :
    declaration_names b = (inputs, states) ->
    NoDup ((inputs ++ states) ++ map ABtor2.operatorName (ABtor2.btorOperators b)).
  Proof.
    unfold declaration_names.
    match goal with |- context[partition ?f ?xs] =>
      pose proof (partition_permutation f xs) as Hperm;
      destruct (partition f xs) as [yes no]
    end.
    intros [= <- <-]. rewrite <- map_app.
    eapply Permutation_NoDup; [apply Permutation_app_tail, Permutation_map, Hperm|].
    apply ABtor2.btorNoDupNames.
  Qed.

  Let combine_unique {A B} (xs : list A) (ys : list B) x x' y y' :
    In (x, y) (combine xs ys) -> In (x', y') (combine xs ys) ->
    NoDup xs -> NoDup ys ->
    x = x' \/ y = y' -> (x, y) = (x', y').
  Proof.
    revert ys. induction xs as [|a xs IH]; intros [|b ys]; cbn; try tauto.
    intros Hin Hin' Hxs Hys. inversion Hxs as [|? ? Hx Hxs']; subst.
    inversion Hys as [|? ? Hy Hys']; subst.
    destruct Hin as [Heq|Hin], Hin' as [Heq'|Hin']; intro Hsame.
    - congruence.
    - inversion Heq; subst. destruct Hsame; subst; exfalso; eauto using in_combine_l, in_combine_r.
    - inversion Heq'; subst. destruct Hsame; subst; exfalso; eauto using in_combine_l, in_combine_r.
    - eauto.
  Qed.

  Let paired_names_unique {A B} (xs xs' : list A) (ys ys' : list B) x x' y y' :
    let pairs := combine xs ys ++ combine xs' ys' in
    NoDup (xs ++ xs') -> NoDup (ys ++ ys') ->
    In (x, y) pairs -> In (x', y') pairs ->
    x = x' \/ y = y' -> (x, y) = (x', y').
  Proof.
    cbv zeta. intros Hxs Hys. disjoint_saturate.
    rewrite !in_app_iff. intros [Hin|Hin] [Hin'|Hin'] Hsame;
      try (eapply combine_unique; eassumption).
    all: apply in_combine_l in Hin as Hl; apply in_combine_l in Hin' as Hl';
      apply in_combine_r in Hin, Hin'; destruct Hsame; subst; exfalso;
      match goal with D : disjoint ?l ?r, L : In ?x ?l, R : In ?x ?r |- _ =>
        exact (disjoint_l_intro _ _ _ _ D L R)
      end.
  Qed.

  #[program]
  Definition construct_name_map (orig cert : ABtor2.btor) : result (NameMap.t orig cert) :=
    let '(orig_inputs, orig_states) := declaration_names orig in
    let '(cert_inputs, cert_states) := declaration_names cert in
    let pairs := (List.combine orig_inputs cert_inputs ++ List.combine orig_states cert_states)%list in
    let* Hsorts := assert_dec (Forall (fun p =>
      ABtor2.btorEnv orig (fst p) = ABtor2.btorEnv cert (snd p) /\
      ABtor2.btorEnv orig (fst p) <> None) pairs)
      "Mapped BTOR names must have matching sorts"%string in
    ret {|
      NameMap.pairs := pairs;
      NameMap.env_wf := fun n _ _ => exist _ (opt_def (Btor2.Sort.BitVec 1) (ABtor2.btorEnv orig n)) _;
    |}. 
  Next Obligation.
    rewrite Forall_forall in Hsorts. specialize (Hsorts (n, s) ltac:(assumption)). cbn in Hsorts.
    destruct (ABtor2.btorEnv orig n); cbn; intuition congruence.
  Qed.

  Local Ltac declaration_facts :=
    repeat match goal with
    | E : (_, _) = declaration_names ?b |- _ =>
      apply eq_sym, declaration_names_wf, NoDup_app_iff in E as [? [_ ?]]
    end.

  Next Obligation.
    declaration_facts.
    enough ((n1', n2) = (n1, n2)) by congruence.
    eapply paired_names_unique; [| |eassumption|eassumption|]; auto.
  Qed.
  Next Obligation.
    declaration_facts.
    enough ((n1, n2') = (n1, n2)) by congruence.
    eapply paired_names_unique; [| |eassumption|eassumption|]; auto.
  Qed.
  Next Obligation.
    declaration_facts. disjoint_saturate. apply in_app_iff in H as [Hin|Hin];
      eauto using disjoint_l_intro, in_combine_l.
  Qed.
  Next Obligation.
    declaration_facts. disjoint_saturate. apply in_app_iff in H as [Hin|Hin];
      eauto using disjoint_l_intro, in_combine_r.
  Qed.
End construct_name_map.

Lemma not_and_or_iff P Q : ~ (P /\ Q) <-> (~ P \/ ~ Q).
Proof. split. { apply not_and_or. } { apply or_not_and. } Qed.

Lemma NNPP_iff P : ~ ~ P <-> P.
Proof. split. { apply NNPP. } { firstorder. } Qed.

Lemma imply_or_iff P Q : (~ P \/ Q) <-> (P -> Q).
Proof. split. { apply or_to_imply. } { apply imply_to_or. } Qed.

Section query_specs.
  Import Btor2.
  Import Btor2.Abstract.
  Import SMTLib (unsatisfiable, satisfiable, satisfied_by, term_reflect, term_satisfied_by).

  Definition value_btor_to_smt {s} : Sort.interp s -> SMTLib.interp_sort (transfer_sort s) :=
    match s with Sort.BitVec n => fun v => v end.

  Definition value_smt_to_btor {s} : SMTLib.interp_sort (transfer_sort s) -> Sort.interp s :=
    match s with Sort.BitVec n => fun v => v end.

  Definition state_of_valuation {env} (transfer_name : string -> string) (ρ : SMTLib.valuation) : State.t := fun s r =>
    value_smt_to_btor (ρ (transfer_ref transfer_name r)).

  Theorem transfer_expr_correct env tn ρ s (e : expr s) :
    value_smt_to_btor (SMTLib.interp_term ρ (transfer_expr tn e)) = eval (state_of_valuation tn ρ) e.
  Proof.
    induction e. all: simpl in *.
    all: repeat
      match goal with
      | [ IH : SMTLib.interp_term _ (transfer_expr _ _) = eval _ _ |- _ ] =>
      rewrite IH; clear IH
      end.
    all: try reflexivity.
    - rewrite BV.red_and_as_eq. reflexivity.
    - rewrite BV.red_or_as_neq. reflexivity.
    - (* iff *)
      destruct (eval (state_of_valuation tn ρ) e1) using BV.bv1_cases;
      destruct (eval (state_of_valuation tn ρ) e2) using BV.bv1_cases.
      all: reflexivity.
    - (* impl *)
      destruct (eval (state_of_valuation tn ρ) e1) using BV.bv1_cases;
      destruct (eval (state_of_valuation tn ρ) e2) using BV.bv1_cases.
      all: reflexivity.
    - (* equality *)
      destruct s. apply (f_equal bool_to_bv). simpl.
      simpl in IHe1. rewrite IHe1.
      simpl in IHe2. rewrite IHe2.
      reflexivity.
    - (* inequality *)
      destruct s. apply (f_equal bool_to_bv). simpl.
      simpl in IHe1. rewrite IHe1.
      simpl in IHe2. rewrite IHe2.
      reflexivity.
    - (* ite *)
      destruct (eval (state_of_valuation tn ρ) e1) using BV.bv1_cases.
      all: reflexivity.
  Qed.

  Ltac simpl_reflect :=
    repeat first
      [ apply (proj2 (SMTLib.smt_reflect_singleton _ _))
      | apply SMTLib.term_reflect_not
      | apply (proj2 (SMTLib.and_all_as_smt_reflect _ _))
      | apply SMTLib.smt_reflect_map
      | apply SMTLib.smt_reflect_concat
      ].

  Lemma transfer_combinational_spec env tn var :
    SMTLib.term_reflect
      (transfer_combinational tn var)
      (fun ρ => state_of_valuation tn ρ _ (operatorRef var) = eval (state_of_valuation tn ρ) (operatorExpr var)).
  Proof.
    eapply SMTLib.term_reflect_proper; [reflexivity|idtac|solve [apply SMTLib.term_reflect_eq]].
    intros ρ. destruct var. destruct operatorSort0.
    simpl.
    setoid_rewrite <- transfer_expr_correct.
    unfold state_of_valuation, transfer_ref. simpl.
    reflexivity.
  Qed.

  Lemma transfer_prop_spec env tn prop:
    SMTLib.term_reflect
      (transfer_prop tn prop)
      (fun ρ => eval (state_of_valuation tn ρ) prop = BV.zeros 1).
  Proof.
    unfold transfer_prop.
    setoid_rewrite <- transfer_expr_correct with (tn := tn).
    eapply SMTLib.term_reflect_is_zero.
  Qed.

  Lemma transfer_props_hold_spec env tn props :
    SMTLib.smt_reflect
      (transfer_props_hold tn props)
      (fun ρ => Forall (fun (e : expr (Sort.BitVec 1)) => eval (state_of_valuation tn ρ) e = BV.zeros 1) props).
  Proof. simpl_reflect. apply transfer_prop_spec. Qed.

  Lemma transfer_props_violated_spec env tn props :
    SMTLib.smt_reflect
      (transfer_props_violated tn props)
      (fun ρ => ~ Forall (fun (e : expr (Sort.BitVec 1)) => eval (state_of_valuation tn ρ) e = BV.zeros 1) props).
  Proof. simpl_reflect. apply transfer_prop_spec. Qed.

  Lemma and_True_l_iff P : (True /\ P) <-> P. Proof. tauto. Qed.
  Lemma and_True_r_iff P : (P /\ True) <-> P. Proof. tauto. Qed.

  Lemma transfer_state_inits_spec env tn vars :
    SMTLib.smt_reflect
      (transfer_state_inits tn vars)
      (fun ρ => let st := state_of_valuation tn ρ in
        Forall (has_state_init st) vars).
  Proof.
    unfold transfer_state_inits.
    induction vars; simp map_opt.
    - setoid_rewrite Forall_nil_iff. apply SMTLib.smt_reflect_nil.
    - setoid_rewrite Forall_cons_iff.
      unfold has_state_init.
      destruct (ABtor2.stateInit a); simpl.
      + apply SMTLib.smt_reflect_cons; [clear IHvars|exact IHvars].
        eapply SMTLib.term_reflect_proper; [reflexivity|idtac|solve [apply SMTLib.term_reflect_eq]].
        intros ρ. destruct a. destruct stateSort0.
        setoid_rewrite <- transfer_expr_correct.
        unfold state_of_valuation, transfer_ref. simpl.
        reflexivity.
      + setoid_rewrite and_True_l_iff. exact IHvars.
  Qed.

  Lemma transfer_state_nexts_spec env tn_current tn_next vars :
    SMTLib.smt_reflect
      (transfer_state_nexts tn_current tn_next vars)
      (fun ρ => let st tn := state_of_valuation tn ρ in
        Forall (has_state_next (st tn_current) (st tn_next)) vars).
  Proof.
    unfold transfer_state_nexts.
    induction vars; simp map_opt.
    - setoid_rewrite Forall_nil_iff. apply SMTLib.smt_reflect_nil.
    - setoid_rewrite Forall_cons_iff.
      unfold has_state_next.
      destruct (ABtor2.stateNext a); simpl.
      + apply SMTLib.smt_reflect_cons; [clear IHvars|exact IHvars].
        eapply SMTLib.term_reflect_proper; [reflexivity|idtac|solve [apply SMTLib.term_reflect_eq]].
        intros ρ. destruct a. destruct stateSort0.
        setoid_rewrite <- transfer_expr_correct.
        unfold state_of_valuation, transfer_ref. simpl.
        reflexivity.
      + setoid_rewrite and_True_l_iff. exact IHvars.
  Qed.

  Section initial_state.
    Lemma query_init_state_bad_spec b :
      SMTLib.smt_reflect
        (query_init_state_bad b)
        (fun ρ =>
          let st := state_of_valuation id ρ in
          is_initial b st /\ is_valid b st /\ ~ is_safe b st
        ).
    Proof.
      simpl_reflect; expect 3.
      - apply transfer_state_inits_spec.
      - apply transfer_combinational_spec.
      - apply transfer_prop_spec.
    Qed.

    Let as_valuation {env} (st : State.t) : SMTLib.valuation := fun c =>
      match SMTLib.symSort c as s return SMTLib.interp_sort s with
      | SMTLib.Sort_BitVec w_smt =>
        match dec (env (SMTLib.symName c) = Some (Sort.BitVec w_smt)) with
        | left E => st _ (Ref.Mk env (Sort.BitVec w_smt) (SMTLib.symName c) E)
        | right _ => BV.zeros w_smt
        end
      | SMTLib.Sort_Bool => false
      end.
  
    Let as_valuation_correct : forall {env} st, state_of_valuation id (as_valuation st) = st.
    Proof.
      unfold state_of_valuation, as_valuation.
      intros.
      apply functional_extensionality_dep. intros s.
      apply functional_extensionality_dep. intros [name Hsort].
      simpl.
      destruct s as [w]; expect 1.
      simpl.
      rewrite dec_yes with (prf := Hsort).
      reflexivity.
    Qed.

    Lemma query_init_state_bad_unsat b :
      SMTLib.unsatisfiable (query_init_state_bad b) ->
      forall st,
        is_initial b st -> is_valid b st -> is_safe b st.
    Proof.
      simpl.
      intros Hunsat st Hinitial Hvalid.
      specialize (Hunsat (as_valuation st)).
      pose proof (query_init_state_bad_spec b).
      unfold SMTLib.smt_reflect in H. rewrite H in Hunsat. clear H.
      rewrite ! not_and_or_iff in Hunsat.
      do 2 rewrite imply_or_iff in Hunsat.
      rewrite ! NNPP_iff in Hunsat.
      rewrite as_valuation_correct in Hunsat.
      apply Hunsat. { apply Hinitial. } { apply Hvalid. }
    Qed.
  End initial_state.

  Section inductive.
    Lemma query_inductive_violation_spec b :
      SMTLib.smt_reflect
        (query_inductive_violation b)
        (fun ρ =>
          let st := state_of_valuation (Tag.tag_name Tag.Current) ρ in
          let st' := state_of_valuation (Tag.tag_name Tag.Next) ρ in
          is_valid b st
          /\ is_valid b st'
          /\ is_next b st st'
          /\ is_safe b st
          /\ ~ is_safe b st'
        ).
    Proof.
      simpl_reflect; expect 5.
      - apply transfer_combinational_spec.
      - apply transfer_combinational_spec.
      - apply transfer_state_nexts_spec.
      - apply transfer_prop_spec.
      - apply transfer_prop_spec.
    Qed.

    Let as_valuation {env} (st : Tag.t -> State.t) : SMTLib.valuation := fun c =>
      match Tag.split_name (SMTLib.symName c) with
      | None => 
        match SMTLib.symSort c as s return SMTLib.interp_sort s with
        | SMTLib.Sort_BitVec w_smt => BV.zeros w_smt
        | SMTLib.Sort_Bool => false
        end
      | Some (t, name) => 
        match SMTLib.symSort c as s return SMTLib.interp_sort s with
        | SMTLib.Sort_BitVec w_smt =>
          match dec (env name = Some (Sort.BitVec w_smt)) with
          | left E => st t _ (Ref.Mk env (Sort.BitVec w_smt) name E)
          | right _ => BV.zeros w_smt
          end
        | SMTLib.Sort_Bool => false
        end
      end.

    Let as_valuation_correct : forall {env} t st, state_of_valuation (Tag.tag_name t) (as_valuation st) = st t.
    Proof.
      unfold state_of_valuation, as_valuation.
      intros.
      apply functional_extensionality_dep. intros s.
      apply functional_extensionality_dep. intros [name Hsort].
      simpl.
      destruct s as [w]; expect 1.
      rewrite Tag.split_tag_name.
      simpl.
      rewrite dec_yes with (prf := Hsort).
      reflexivity.
    Qed.

    Lemma query_inductive_violation_unsat b :
      SMTLib.unsatisfiable (query_inductive_violation b) ->
      forall st st',
        is_valid b st ->
        is_valid b st' ->
        is_next b st st' ->
        is_safe b st ->
        is_safe b st'.
    Proof.
      simpl.
      intros Hunsat st st' Hvalid1 Hvalid2 Htransition Hsafe1.
      specialize (Hunsat (as_valuation (Tag.select st st'))).
      pose proof (query_inductive_violation_spec b) as H.
      unfold SMTLib.smt_reflect in H. rewrite H in Hunsat. clear H.
      rewrite ! not_and_or_iff in Hunsat.
      do 4 rewrite imply_or_iff in Hunsat.
      rewrite ! NNPP_iff in Hunsat.
      rewrite ! as_valuation_correct in Hunsat.
      apply Hunsat.
      { apply Hvalid1. } { apply Hvalid2. }
      { apply Htransition. } { apply Hsafe1. }
    Qed.
  End inductive.

  Definition states_match_on {b1 b2} (m : NameMap.t b1 b2) (st1 : @State.t (ABtor2.btorEnv b1)) (st2 : @State.t (ABtor2.btorEnv b2)) :=
    forall s (r1 : Ref.t s) (r2 : Ref.t s) (common : In (Ref.refName r1, Ref.refName r2) (NameMap.pairs m)),
      st1 s r1 = st2 s r2.
    
  Section property_refinement.
    Lemma query_refines_property_spec b1 b2 m :
      SMTLib.smt_reflect
        (query_refines_property b1 b2 m)
        (fun ρ =>
          let st1 := state_of_valuation (NameMap.tag m NameMap.Tag.Original) ρ in
          let st2 := state_of_valuation (NameMap.tag m NameMap.Tag.Certificate) ρ in
          is_valid b1 st1
          /\ is_valid b2 st2
          /\ is_safe b2 st2
          /\ ~ is_safe b1 st1
        ).
    Proof.
      simpl_reflect; expect 4.
      - apply transfer_combinational_spec.
      - apply transfer_combinational_spec.
      - apply transfer_prop_spec.
      - apply transfer_prop_spec.
    Qed.

    Let as_valuation {env_orig env_cert} (st_orig : @State.t env_orig) (st_cert : @State.t env_cert)
        : SMTLib.valuation := fun c =>
      match SMTLib.symSort c as s return SMTLib.interp_sort s with
      | SMTLib.Sort_BitVec w =>
        let read {env} (st : @State.t env) name :=
          match dec (env name = Some (Sort.BitVec w)) with
          | left wf => st _ (Ref.Mk env _ name wf)
          | right _ => BV.zeros w
          end in
        match NameMap.Tag.split_name (SMTLib.symName c) with
        | Some (NameMap.Tag.Original, name) => read st_orig name
        | Some (NameMap.Tag.Certificate, name) => read st_cert name
        | None => BV.zeros w
        end
      | SMTLib.Sort_Bool => false
      end.

    Let as_valuation_correct_orig {orig cert} (m : NameMap.t orig cert)
        (st_orig : @State.t (btorEnv orig)) (st_cert : @State.t (btorEnv cert)) :
      state_of_valuation (NameMap.tag m NameMap.Tag.Original) (as_valuation st_orig st_cert) = st_orig.
    Proof.
      apply functional_extensionality_dep. intros [w].
      apply functional_extensionality_dep. intros [name Hsort].
      unfold state_of_valuation, as_valuation. simpl.
      rewrite NameMap.split_tag_orig.
      rewrite dec_yes with (prf := Hsort).
      reflexivity.
    Qed.

    Let as_valuation_correct_cert {b1 b2} (m : NameMap.t b1 b2)
        (st_orig : @State.t (btorEnv b1)) (st_cert : @State.t (btorEnv b2)) :
      states_match_on m st_orig st_cert ->
      state_of_valuation (NameMap.tag m NameMap.Tag.Certificate) (as_valuation st_orig st_cert) = st_cert.
    Proof.
      intros Hmatch. apply functional_extensionality_dep. intros [w].
      apply functional_extensionality_dep. intros [name Hsort].
      unfold state_of_valuation, as_valuation. simpl.
      (* TODO: AI proof. Clean me up. *)
      destruct (NameMap.split_tag_cert m name) as [Hprivate | [orig [Hin Hshared]]].
      - rewrite Hprivate, dec_yes with (prf := Hsort). reflexivity.
      - rewrite Hshared. unfold states_match_on in Hmatch.
        unfold NameMap.refs_of_names in Hmatch.
        destruct (NameMap.env_wf m orig name Hin) as [s [Horig Hcert]].
        assert (s = Sort.BitVec w) by congruence. subst s.
        rewrite dec_yes with (prf := Horig).
        replace Hsort with Hcert by apply ProofIrrelevance.proof_irrelevance.
        apply (Hmatch (Sort.BitVec w)). exact Hin.
    Qed.

    Lemma query_refines_property_unsat orig cert m :
      SMTLib.unsatisfiable (query_refines_property orig cert m) ->
      forall (st_orig : @State.t (btorEnv orig)) (st_cert : @State.t (btorEnv cert)),
        states_match_on m st_orig st_cert ->
        is_valid orig st_orig ->
        is_valid cert st_cert ->
        is_safe cert st_cert ->
        is_safe orig st_orig.
    Proof.
      intros Hunsat st_orig st_cert Hmatch Hvalid_orig Hvalid_cert Hsafe_cert.
      apply NNPP. intro Hunsafe_orig.
      apply (Hunsat (as_valuation st_orig st_cert)).
      apply (proj2 (query_refines_property_spec orig cert m _)).
      rewrite as_valuation_correct_orig.
      rewrite as_valuation_correct_cert by exact Hmatch.
      auto.
    Qed.
  End property_refinement.

  Definition is_initial_on b st f :=
    Forall (has_state_init st) (filter f (btorStates b)).
  
  Section reset_refinement.
    Lemma query_refines_reset_spec b1 b2 m :
      SMTLib.smt_reflect
        (query_refines_reset b1 b2 m)
        (fun ρ =>
          (* These will be the same, restricted to their own envs *)
          let st1 := state_of_valuation (NameMap.tag m NameMap.Tag.Original) ρ in
          let st2 := state_of_valuation (NameMap.tag m NameMap.Tag.Certificate) ρ in
          is_valid b1 st1
          /\ is_initial b1 st1
          /\ is_valid b2 st2
          /\ ~ is_initial_on b2 st2 (is_common_state m)
        ).
    Proof.
      simpl_reflect; expect 4.
      - apply transfer_combinational_spec.
      - apply transfer_state_inits_spec.
      - apply transfer_combinational_spec.
      - apply transfer_state_inits_spec.
    Qed.

    (* TODO: Duplicated from above. Should probably remove duplication *)

    Let as_valuation {env_orig env_cert} (st_orig : @State.t env_orig) (st_cert : @State.t env_cert)
        : SMTLib.valuation := fun c =>
      match SMTLib.symSort c as s return SMTLib.interp_sort s with
      | SMTLib.Sort_BitVec w =>
        let read {env} (st : @State.t env) name :=
          match dec (env name = Some (Sort.BitVec w)) with
          | left wf => st _ (Ref.Mk env _ name wf)
          | right _ => BV.zeros w
          end in
        match NameMap.Tag.split_name (SMTLib.symName c) with
        | Some (NameMap.Tag.Original, name) => read st_orig name
        | Some (NameMap.Tag.Certificate, name) => read st_cert name
        | None => BV.zeros w
        end
      | SMTLib.Sort_Bool => false
      end.

    Let as_valuation_correct_orig {orig cert} (m : NameMap.t orig cert)
        (st_orig : @State.t (btorEnv orig)) (st_cert : @State.t (btorEnv cert)) :
      state_of_valuation (NameMap.tag m NameMap.Tag.Original) (as_valuation st_orig st_cert) = st_orig.
    Proof.
      apply functional_extensionality_dep. intros [w].
      apply functional_extensionality_dep. intros [name Hsort].
      unfold state_of_valuation, as_valuation. simpl.
      rewrite NameMap.split_tag_orig.
      rewrite dec_yes with (prf := Hsort).
      reflexivity.
    Qed.

    Let as_valuation_correct_cert {b1 b2} (m : NameMap.t b1 b2)
        (st_orig : @State.t (btorEnv b1)) (st_cert : @State.t (btorEnv b2)) :
      states_match_on m st_orig st_cert ->
      state_of_valuation (NameMap.tag m NameMap.Tag.Certificate) (as_valuation st_orig st_cert) = st_cert.
    Proof.
      intros Hmatch. apply functional_extensionality_dep. intros [w].
      apply functional_extensionality_dep. intros [name Hsort].
      unfold state_of_valuation, as_valuation. simpl.
      (* TODO: AI proof. Clean me up. *)
      destruct (NameMap.split_tag_cert m name) as [Hprivate | [orig [Hin Hshared]]].
      - rewrite Hprivate, dec_yes with (prf := Hsort). reflexivity.
      - rewrite Hshared.
        unfold NameMap.refs_of_names in Hmatch.
        destruct (NameMap.env_wf m orig name Hin) as [s [Horig Hcert]].
        assert (s = Sort.BitVec w) by congruence. subst s.
        rewrite dec_yes with (prf := Horig).
        replace Hsort with Hcert by apply ProofIrrelevance.proof_irrelevance.
        apply (Hmatch (Sort.BitVec w)). exact Hin.
    Qed.

    Lemma query_refines_reset_unsat orig cert m :
      SMTLib.unsatisfiable (query_refines_reset orig cert m) ->
      forall (st_orig : @State.t (btorEnv orig)) (st_cert : @State.t (btorEnv cert)),
        states_match_on m st_orig st_cert -> (* ! Not from query. External assumption. ! *)
        is_valid orig st_orig ->
        is_initial orig st_orig ->
        is_valid cert st_cert ->
        is_initial_on cert st_cert (is_common_state m).
    Proof.
      intros Hunsat st_orig st_cert Hmatch Hvalid_orig Hinitial_orig Hvalid_cert.
      apply NNPP. intro Hnon_initial_cert.
      apply (Hunsat (as_valuation st_orig st_cert)).
      apply (proj2 (query_refines_reset_spec orig cert m _)).
      rewrite as_valuation_correct_orig.
      rewrite as_valuation_correct_cert by exact Hmatch.
      auto.
    Qed.
  End reset_refinement.

  Definition is_next_on b st1 st2 f :=
    Forall (has_state_next st1 st2) (filter f (btorStates b)).

  Section transition_refinement.
    Lemma query_refines_transition_spec b1 b2 m :
      SMTLib.smt_reflect
        (query_refines_transition b1 b2 m)
        (fun ρ =>
          (* These will be the same, restricted to their own envs *)
          let n_orig_current n := Tag.tag_name Tag.Current (NameMap.tag m NameMap.Tag.Original    n) in
          let st_orig_current := state_of_valuation n_orig_current ρ in
          let n_orig_next n    := Tag.tag_name Tag.Next    (NameMap.tag m NameMap.Tag.Original    n) in
          let st_orig_next := state_of_valuation n_orig_next ρ in
          let n_cert_current n := Tag.tag_name Tag.Current (NameMap.tag m NameMap.Tag.Certificate n) in
          let st_cert_current := state_of_valuation n_cert_current ρ in
          let n_cert_next n    := Tag.tag_name Tag.Next    (NameMap.tag m NameMap.Tag.Certificate n) in
          let st_cert_next := state_of_valuation n_cert_next ρ in
          is_valid b1 st_orig_current
          /\ is_valid b1 st_orig_next
          /\ is_next b1 st_orig_current st_orig_next
          /\ is_valid b2 st_cert_current
          /\ is_valid b2 st_cert_next
          /\ ~ is_next_on b2 st_cert_current st_cert_next (is_common_state m)).
    Proof.
      simpl_reflect; expect 6.
      - apply transfer_combinational_spec.
      - apply transfer_combinational_spec.
      - apply transfer_state_nexts_spec.
      - apply transfer_combinational_spec.
      - apply transfer_combinational_spec.
      - apply transfer_state_nexts_spec.
    Qed.

    Let as_valuation {env1 env2}
        (st_orig_current st_orig_next : @State.t env1)
        (st_cert_current st_cert_next : @State.t env2) : SMTLib.valuation := fun c =>
      match SMTLib.symSort c as s return SMTLib.interp_sort s with
      | SMTLib.Sort_BitVec w =>
        let read {env} (st : @State.t env) name :=
          match dec (env name = Some (Sort.BitVec w)) with
          | left wf => st _ (Ref.Mk env _ name wf)
          | right _ => BV.zeros w
          end in
        match Tag.split_name (SMTLib.symName c) with
        | Some (Tag.Current, tg_name) =>
          match NameMap.Tag.split_name tg_name with
          | Some (NameMap.Tag.Original, name) => read st_orig_current name
          | Some (NameMap.Tag.Certificate, name) => read st_cert_current name
          | None => BV.zeros w
          end
        | Some (Tag.Next, tg_name) =>
          match NameMap.Tag.split_name tg_name with
          | Some (NameMap.Tag.Original, name) => read st_orig_next name
          | Some (NameMap.Tag.Certificate, name) => read st_cert_next name
          | None => BV.zeros w
          end
        | None => BV.zeros w
        end
      | SMTLib.Sort_Bool => false
      end.

    Let as_valuation_correct_orig_current b1 b2 (m : NameMap.t b1 b2)
        (st_orig_current st_orig_next : @State.t (btorEnv b1))
        (st_cert_current st_cert_next : @State.t (btorEnv b2)) :
      state_of_valuation (fun n => Tag.tag_name Tag.Current (NameMap.tag m NameMap.Tag.Original n))
        (as_valuation st_orig_current st_orig_next st_cert_current st_cert_next) = st_orig_current.
    Proof.
      apply functional_extensionality_dep. intros [w].
      apply functional_extensionality_dep. intros [name Hsort].
      unfold state_of_valuation, as_valuation. simpl.
      rewrite NameMap.split_tag_orig.
      rewrite dec_yes with (prf := Hsort).
      reflexivity.
    Qed.

    Let as_valuation_correct_orig_next b1 b2 (m : NameMap.t b1 b2)
        (st_orig_current st_orig_next : @State.t (btorEnv b1))
        (st_cert_current st_cert_next : @State.t (btorEnv b2)) :
      state_of_valuation (fun n => Tag.tag_name Tag.Next (NameMap.tag m NameMap.Tag.Original n))
        (as_valuation st_orig_current st_orig_next st_cert_current st_cert_next) = st_orig_next.
    Proof.
      apply functional_extensionality_dep. intros [w].
      apply functional_extensionality_dep. intros [name Hsort].
      unfold state_of_valuation, as_valuation. simpl.
      rewrite NameMap.split_tag_orig.
      rewrite dec_yes with (prf := Hsort).
      reflexivity.
    Qed.

    Let as_valuation_correct_cert_current b1 b2 (m : NameMap.t b1 b2)
        (st_orig_current st_orig_next : @State.t (btorEnv b1))
        (st_cert_current st_cert_next : @State.t (btorEnv b2)) :
      states_match_on m st_orig_current st_cert_current ->
      state_of_valuation (fun n => Tag.tag_name Tag.Current (NameMap.tag m NameMap.Tag.Certificate n))
        (as_valuation st_orig_current st_orig_next st_cert_current st_cert_next) = st_cert_current.
    Proof.
      intros Hmatch. apply functional_extensionality_dep. intros [w].
      apply functional_extensionality_dep. intros [name Hsort].
      unfold state_of_valuation, as_valuation. simpl.
      destruct (NameMap.split_tag_cert m name) as [Hprivate | [orig [Hin Hshared]]].
      - rewrite Hprivate, dec_yes with (prf := Hsort). reflexivity.
      - rewrite Hshared.
        unfold NameMap.refs_of_names in Hmatch.
        destruct (NameMap.env_wf m orig name Hin) as [s [Horig Hcert]].
        assert (s = Sort.BitVec w) by congruence. subst s.
        rewrite dec_yes with (prf := Horig).
        replace Hsort with Hcert by apply ProofIrrelevance.proof_irrelevance.
        apply (Hmatch (Sort.BitVec w)). exact Hin.
    Qed.

    Let as_valuation_correct_cert_next b1 b2 (m : NameMap.t b1 b2)
        (st_orig_current st_orig_next : @State.t (btorEnv b1))
        (st_cert_current st_cert_next : @State.t (btorEnv b2)) :
      states_match_on m st_orig_next st_cert_next ->
      state_of_valuation (fun n => Tag.tag_name Tag.Next (NameMap.tag m NameMap.Tag.Certificate n))
        (as_valuation st_orig_current st_orig_next st_cert_current st_cert_next) = st_cert_next.
    Proof.
      intros Hmatch. apply functional_extensionality_dep. intros [w].
      apply functional_extensionality_dep. intros [name Hsort].
      unfold state_of_valuation, as_valuation. simpl.
      destruct (NameMap.split_tag_cert m name) as [Hprivate | [orig [Hin Hshared]]].
      - rewrite Hprivate, dec_yes with (prf := Hsort). reflexivity.
      - rewrite Hshared.
        unfold NameMap.refs_of_names in Hmatch.
        destruct (NameMap.env_wf m orig name Hin) as [s [Horig Hcert]].
        assert (s = Sort.BitVec w) by congruence. subst s.
        rewrite dec_yes with (prf := Horig).
        replace Hsort with Hcert by apply ProofIrrelevance.proof_irrelevance.
        apply (Hmatch (Sort.BitVec w)). exact Hin.
    Qed.

    Lemma query_refines_transition_unsat b1 b2 m :
      SMTLib.unsatisfiable (query_refines_transition b1 b2 m) ->
      forall (st_orig_current st_orig_next : @State.t (btorEnv b1))
        (st_cert_current st_cert_next : @State.t (btorEnv b2)),
        states_match_on m st_orig_current st_cert_current ->
        states_match_on m st_orig_next st_cert_next ->
        is_valid b1 st_orig_current ->
        is_valid b1 st_orig_next ->
        is_next b1 st_orig_current st_orig_next ->
        is_valid b2 st_cert_current ->
        is_valid b2 st_cert_next ->
        is_next_on b2 st_cert_current st_cert_next (is_common_state m).
    Proof.
      intros Hunsat * Hconsistent_current Hconsistent_next
             Hvalid_orig_current Hvalid_orig_next 
             Htransition_orig
             Hvalid_cert_current Hvalid_cert_next.
      apply NNPP. intros Hnot_transition_cert.
      apply (Hunsat (as_valuation st_orig_current st_orig_next st_cert_current st_cert_next)).
      apply (proj2 (query_refines_transition_spec b1 b2 m _)).
      simpl.
      rewrite !
        as_valuation_correct_orig_current,
        as_valuation_correct_orig_next,
        as_valuation_correct_cert_current,
        as_valuation_correct_cert_next by assumption.
      auto 7.
    Qed.
  End transition_refinement.
End query_specs.

Section correctness.
  Import Btor2.
  Import Btor2.Abstract.

  Theorem inductive_check_correct b :
    SMTLib.unsatisfiable (query_init_state_bad b) ->
    SMTLib.unsatisfiable (query_inductive_violation b) ->
    safe_model b.
  Proof.
    intro Hinit_safe_unsat.
    assert (Hinit_safe : forall st, is_valid b st -> is_initial b st -> is_safe b st).
      { intros st Hvalid Hinitial. apply query_init_state_bad_unsat. all: assumption. }
    clear Hinit_safe_unsat.

    intro Htransition_safe_unsat.
    assert (Htransition_safe : forall st1 st2, is_valid b st1 -> is_valid b st2 -> is_next b st1 st2 -> is_safe b st1 -> is_safe b st2). {
      intros st1 st2 Hvalid1 Hvalid2 Hstep Hsafe.
      apply query_inductive_violation_unsat with (st:=st1) (st':=st2).
      all: assumption.
    }
    clear Htransition_safe_unsat.

    intros st Hreachable.
    unfold safe_model.
    destruct Hreachable as [st [Hvalid Hinitial] | st0 st [Hvalid Hinitial] Hreachable].
    - apply Hinit_safe; assumption.
    - assert (Hsafe0 : is_safe b st0) by (apply Hinit_safe; crush).
      clear Hinitial Hvalid.
      induction Hreachable. all: intuition eauto.
  Qed.

  Definition transfer_state {b1} (b2 : ABtor2.btor) (m : NameMap.t b1 b2) (st1 : @State.t (btorEnv b1)) : @State.t (btorEnv b2) :=
    run_operators (btorOperators b2) (fun s r =>
      match find (fun entry => String.eqb (snd entry) (Ref.refName r)) (NameMap.pairs m) with
      | Some (src, _) =>
        match dec (btorEnv b1 src = Some s) with
        | left wf => st1 s (Ref.Mk (btorEnv b1) s src wf)
        | right _ => State.empty_default s r
        end
      | None => State.empty_default s r
      end).

  Lemma transfer_state_match {b1} b2 (m : NameMap.t b1 b2) st :
    states_match_on m st (transfer_state b2 m st).
  Proof.
    intros s [src srcWf] [dst dstWf] Hin.
    (* unfold NameMap.refs_of_names.
     * destruct (NameMap.env_wf m src dst Hin) as [s [wf1 wf2]]. *)
    unfold transfer_state.
    pose proof (NameMap.no_operators_right m src dst Hin).
    rewrite ABtor2.run_operators_preserves
      with (l := StrSet.singleton dst)
      by (simpl; StrSet.setdec).
    simpl.
    destruct (find (fun entry => (snd entry =? dst)%string) (NameMap.pairs m))
      as [[k d]|] eqn:Hfind.
    - apply find_some in Hfind as [Hentry Heq].
      apply String.eqb_eq in Heq. simpl in Heq. subst d.
      replace k with src by (eapply (NameMap.unique_orig m); eassumption).
      now rewrite dec_yes with (prf := srcWf).
    - apply find_none with (x := (src, dst)) in Hfind; [|exact Hin].
      cbn in Hfind. now rewrite String.eqb_refl in Hfind.
  Qed.

  Lemma transfer_state_valid b1 b2 (m : NameMap.t b1 b2) st1 :
    is_valid b2 (transfer_state b2 m st1).
  Proof. apply ABtor2.run_operators_valid. Qed.

  (* See: Baier, Christel. Principles of model checking. 2008. pp 497 (Definition 7.47) *)
  (* TODO: Not sure how validity fits in here *)

  (* Definition 7.47 - (A) *)
  Definition refines_initial b1 b2 (m : NameMap.t b1 b2) :=
    forall st1,
      is_valid b1 st1 ->
      is_initial b1 st1 ->
      exists st2, is_valid b2 st2
           /\ is_initial b2 st2
           /\ states_match_on m st1 st2.

  Lemma split_filter {A} (f : A -> bool) l :
    Permutation l (filter f l ++ filter (fun x => negb (f x)) l).
  Proof.
    induction l; simpl; [apply perm_nil|].
    destruct (f a); simpl.
    - now apply perm_skip.
    - now apply Permutation_cons_app.
  Qed.

  Lemma has_state_init_transfer {env} st1 st2 var :
    st1 =( StrSet.singleton (stateName var) )= st2 ->
    st1 =( state_init_reads var )= st2 ->
    has_state_init st1 var -> has_state_init st2 var.
  Proof.
    unfold has_state_init, state_init_reads. intros Hname Hreads Heval.
    destruct (stateInit var); [|easy].
    rewrite <- Hname by (cbn [stateRef Ref.refName]; StrSet.setdec).
    rewrite Heval.
    apply eval_agree_on_reads.
    apply Hreads.
  Qed.

  Lemma has_operator_transfer {env} st1 st2 var :
    st1 =( StrSet.singleton (operatorName var) )= st2 ->
    st1 =( operator_reads var )= st2 ->
    has_operator st1 var -> has_operator st2 var.
  Proof.
    unfold has_operator, operator_reads. intros Hname Hreads Heval.
    rewrite <- Hname by (cbn [operatorRef Ref.refName]; StrSet.setdec).
    rewrite Heval.
    apply eval_agree_on_reads.
    apply Hreads.
  Qed.

  Lemma run_state_init_correct {env} var (st : @State.t env) :
    ~ StrSet.In (stateName var) (state_init_reads var) ->
    has_state_init (run_state_init var st) var.
  Proof.
    unfold has_state_init, state_init_reads.
    destruct (stateInit var) as [e|] eqn:Hinit; [|easy]. intros Hfresh.
    rewrite run_state_init_sets, Hinit. apply eval_agree_on_reads.
    symmetry. now apply run_state_init_preserves.
  Qed.

  Lemma run_operator_correct {env} op (st : @State.t env) :
    ~ StrSet.In (operatorName op) (operator_reads op) ->
    has_operator (run_operator op st) op.
  Proof.
    intros Hfresh. unfold has_operator. rewrite run_operator_sets.
    apply eval_agree_on_reads. symmetry. now apply run_operator_preserves.
  Qed.

  Lemma states_match_on_transfer_left b1 b2 (m : NameMap.t b1 b2) st1 st1' st2 :
    st1 =( StrSet.of_list (map fst (NameMap.pairs m)))= st1' ->
    states_match_on m st1 st2 -> states_match_on m st1' st2.
  Proof.
    intros Hmatch_common1 Hmatch.
    intros s [n1 wf1] [n2 wf2] Hcommon_names.
    rewrite <- Hmatch_common1; cycle 1. {
      apply StrSet.In_of_list. simpl in *.
      change n1 with (fst (n1, n2)). now apply in_map.
    }
    apply Hmatch. exact Hcommon_names.
  Qed.

  Lemma states_match_on_transfer_right b1 b2 (m : NameMap.t b1 b2) st1 st2 st2' :
    st2 =( StrSet.of_list (map snd (NameMap.pairs m)))= st2' ->
    states_match_on m st1 st2 -> states_match_on m st1 st2'.
  Proof.
    intros Hmatch_common2 Hmatch.
    intros s [n1 wf1] [n2 wf2] Hcommon_names.
    rewrite <- Hmatch_common2; cycle 1. {
      apply StrSet.In_of_list. simpl in *.
      change n2 with (snd (n1, n2)). now apply in_map.
    }
    apply Hmatch. exact Hcommon_names.
  Qed.

  (* The two lists are projections of one evaluation order. A constructor
     consumes whichever definition can be evaluated from the available names. *)
  Inductive reset_stratified {env} : StrSet.t -> list (@stateVar env) -> list (@operatorVar env) -> Prop :=
  | reset_stratified_nil known : reset_stratified known [] []
  | reset_stratified_state known var vars ops :
      ~ StrSet.In (stateName var) known ->
      StrSet.Subset (state_init_reads var) known ->
      reset_stratified (StrSet.add (stateName var) known) vars ops ->
      reset_stratified known (var :: vars) ops
  | reset_stratified_operator known op vars ops :
      ~ StrSet.In (operatorName op) known ->
      StrSet.Subset (operator_reads op) known ->
      reset_stratified (StrSet.add (operatorName op) known) vars ops ->
      reset_stratified known vars (op :: ops).

  Definition btor_reset_stratified b := reset_stratified StrSet.empty (ABtor2.btorStates b) (ABtor2.btorOperators b).

  Lemma exfalso_iff P : (False -> P) <-> True. Proof. tauto. Qed.
  Lemma true_implies_iff P : (True -> P) <-> P. Proof. tauto. Qed.

  (* [known] contains the names already visited in reset order. [shared] contains
     the names copied from the original circuit. Both keep their seed values. *)
  Lemma reset_order_extend {env} (known shared : StrSet.t) vars ops :
    reset_stratified known vars ops ->
    Forall (fun op => ~ StrSet.In (operatorName op) shared) ops ->
    forall seed, exists final,
      final =( StrSet.union known shared )= seed /\
      Forall (fun var => ~ StrSet.In (stateName var) shared -> has_state_init final var) vars /\
      Forall (has_operator final) ops.
  Proof.
    intros Horder.
    induction Horder as [known | known var vars ops Hfresh Hreads _ IH
                               | known op  vars ops Hfresh Hreads _ IH]; intros Hops_private seed.
    - exists seed. split; [reflexivity|auto].
    - setoid_rewrite Forall_cons_iff.
      specialize (IH Hops_private).
      assert (Hsubset :
        StrSet.Subset
          (StrSet.union known shared)
          (StrSet.union (StrSet.add (stateName var) known) shared))
        by StrSet.setdec.
      (* We execute the shared state, and keep the exclusive state from the seed *)
      destruct (dec (StrSet.In (stateName var) shared)) as [Hshared|Hprivate].
      1: specialize (IH seed). 2: specialize (IH (run_state_init var seed)).
      all: destruct IH as [final [H1 [H2 H3]]]; exists final.
      + unpack_goal; [idtac|idtac|assumption|assumption].
        * setoid_rewrite <- Hsubset in H1. apply H1.
        * contradiction. (* shared variables are specifically excluded *)
      + unpack_goal; [idtac|idtac|assumption|assumption].
        * setoid_rewrite <- Hsubset in H1. rewrite H1.
          apply run_state_init_preserves. StrSet.setdec.
        * intros _. (* known *)
          apply (has_state_init_transfer (run_state_init var seed)).
          -- now State.unpack_agree_on.
          -- rewrite Hreads. now State.unpack_agree_on.
          -- apply run_state_init_correct. StrSet.setdec.
    - (* The ops are not shared, we always execute them *)
      apply Forall_cons_iff in Hops_private as [Hop_private Hops_private].
      specialize (IH Hops_private (run_operator op seed)).
      setoid_rewrite Forall_cons_iff.
      destruct IH as [final [H1 [H2 H3]]].
      exists final. unpack_goal; [idtac|assumption|idtac|assumption].
      + State.unpack_agree_on.
        * rewrite H1. apply run_operator_preserves. StrSet.setdec.
        * rewrite H0. apply run_operator_preserves. StrSet.setdec.
      + apply (has_operator_transfer (run_operator op seed)).
        * now State.unpack_agree_on.
        * rewrite Hreads. now State.unpack_agree_on.
        * apply run_operator_correct. StrSet.setdec.
  Qed.

  Theorem query_refines_reset_correct b1 b2 m :
    btor_reset_stratified b2 ->
    SMTLib.unsatisfiable (query_refines_reset b1 b2 m) ->
    refines_initial b1 b2 m.
  Proof.
    intros Horder Hunsat st1 Hvalid1 Hinitial1.
    pose (fixed := StrSet.of_list (map snd (NameMap.pairs m))).
    assert (Hfresh : Forall (fun op => ~ StrSet.In (operatorName op) fixed) (btorOperators b2)). {
      rewrite Forall_forall. intros op Hin Hfixed.
      apply StrSet.In_of_list, in_map_iff in Hfixed as [[src dst] [Heq Hpair]].
      cbn in Heq. subst dst. apply (NameMap.no_operators_right m _ _ Hpair).
      now apply in_map.
    }
    (* Start with the copied values and fill in the private latches and operators. *)
    destruct (reset_order_extend _ fixed _ _ Horder Hfresh (transfer_state b2 m st1))
      as [final [Hagree [Hprivate Hvalid]]].
    assert (Hmatch : states_match_on m st1 final). {
      eapply states_match_on_transfer_right; [|apply transfer_state_match].
      symmetry. intros s r Hin. apply Hagree. now apply StrSet.union_3.
    }
    exists final.
    unpack_goal; [exact Hvalid|idtac|exact Hmatch].
    unfold is_initial. apply Forall_forall. intros var Hin.
    destruct (is_common_state m var) eqn:Hcommon.
    - (* The reset query gives the shared reset equations in the final state. *)
      pose proof (query_refines_reset_unsat _ _ _ Hunsat _ _ Hmatch Hvalid1 Hinitial1 Hvalid) as Hinits.
      unfold is_initial_on in Hinits. rewrite Forall_forall in Hinits.
      apply Hinits. now apply filter_In.
    - (* The extension constructed above gives the private reset equations. *)
      rewrite Forall_forall in Hprivate. apply Hprivate; [assumption|].
      intros Hfixed. apply StrSet.In_of_list, in_map_iff in Hfixed as [[src dst] [Heq Hpair]].
      cbn in Heq. subst dst.
      enough (is_common_state m var = true) by congruence.
      apply existsb_exists. exists (src, stateName var). now rewrite String.eqb_refl.
  Qed.

  (* Definition 7.47 - (B.2) *)
  Definition refines_transition b1 b2 (m : NameMap.t b1 b2) :=
    forall st1 st2 st1',
      states_match_on m st1 st2 ->
      is_valid b1 st1 ->
      is_valid b1 st1' ->
      is_next b1 st1 st1' ->
      is_valid b2 st2 ->
      exists st2', is_valid b2 st2'
            /\ is_next b2 st2 st2'
            /\ states_match_on m st1' st2'.

  Theorem query_refines_transition_correct b1 b2 m :
    SMTLib.unsatisfiable (query_refines_transition b1 b2 m) ->
    refines_transition b1 b2 m.
  Proof.
    intros Hunsat st1 st2 st1' Hmatch Hvalid1 Hvalid1' Htransition1 Hvalid2.
    pose (private := filter (negb ∘ is_common_state m) (btorStates b2)).
    pose (updated := run_state_nexts' private st2 (transfer_state b2 m st1')).
    pose (final := run_operators (btorOperators b2) updated).
    assert (Hmatch' : states_match_on m st1' final). {
      intros s [src wf1] [dst wf2] Hpair.
      pose proof (NameMap.no_operators_right m src dst Hpair) as Hfresh.
      unfold final, updated.
      erewrite run_operators_preserves with (l := StrSet.singleton dst) by (simpl; StrSet.setdec).
      assert (Hprivate : ~ In dst (map stateName private)). {
        intros Hin. apply in_map_iff in Hin as [var [Hname Hin]].
        apply filter_In in Hin as [_ Habsent]. apply Bool.negb_true_iff in Habsent.
        enough (is_common_state m var = true) by congruence.
        unfold is_common_state. rewrite Hname.
        apply existsb_exists. exists (src, dst). now rewrite String.eqb_refl.
      }
      erewrite run_state_nexts_preserves with (l := StrSet.singleton dst) by (simpl; StrSet.setdec).
      apply transfer_state_match. exact Hpair.
    }
    assert (Hvalid' : is_valid b2 final) by apply run_operators_valid.
    exists final. split; [exact Hvalid'|]. split; [|exact Hmatch'].
    pose proof (split_filter (is_common_state m) (btorStates b2)) as Hpartition.
    unfold is_next. rewrite Hpartition, Forall_app. split.
    - eapply query_refines_transition_unsat; eassumption.
    - assert (Hunique : NoDup (map stateName private)). {
        pose proof (btorNoDupNames b2) as Hnames. disjoint_saturate.
        apply (Permutation_map stateName) in Hpartition.
        rewrite map_app in Hpartition. eapply Permutation_NoDup in Hpartition; [|eassumption].
        now apply NoDup_app_iff in Hpartition as [_ [Htail _]].
      }
      pose proof (run_state_nexts_correct private st2 (transfer_state b2 m st1') Hunique) as Hnext.
      apply Forall_forall. intros var Hin. rewrite Forall_forall in Hnext.
      specialize (Hnext var Hin). apply filter_In in Hin as [Hin _].
      unfold has_state_next in *. destruct (stateNext var); [|easy].
      pose proof (in_map stateName _ _ Hin) as Hname.
      pose proof (btorNoDupNames b2). disjoint_saturate.
      unfold final. erewrite run_operators_preserves with (l := StrSet.singleton (stateName var))
        by (cbn [stateRef Ref.refName]; StrSet.setdec).
      exact Hnext.
  Qed.

  (* Definition 7.47 - (B.1)
     Baier uses equality here, but I think we can relax that to (inverse) implication
   *)
  Definition refines_property b1 b2 (m : NameMap.t b1 b2) :=
    forall st1 st2,
      states_match_on m st1 st2 ->
      is_valid b1 st1 ->
      is_valid b2 st2 ->
      is_safe b2 st2 ->
      is_safe b1 st1.

  Theorem query_refines_property_correct b1 b2 m :
    SMTLib.unsatisfiable (query_refines_property b1 b2 m) ->
    refines_property b1 b2 m.
  Proof.
    intros Hunsat st1 st2 Hconsistent Hvalid1 Hvalid2 Hsafe2.
    eapply query_refines_property_unsat; eassumption.
  Qed.

  (* TODO : refines_transition gives single-step. Expand to multi-step *)

  Lemma reachable_from_trans b st1 st2 st3 :
    reachable_from b st1 st2 -> reachable_from b st2 st3 -> reachable_from b st1 st3.
  Proof.
    unfold reachable_from.
    intros. apply (t_trans _ _ st1 st2 st3).
    all: assumption.
  Qed.

  Lemma reachable_chain b st1 st2 :
    reachable b st1 -> reachable_from b st1 st2 -> reachable b st2.
  Proof.
    intros Hreachable1 Hchain.
    destruct Hreachable1 as [init Hinit|init st1 Hinit Hreachable1].
    - eapply ReachableFrom. all: eassumption.
    - eapply ReachableFrom.
      + exact Hinit.
      + eapply reachable_from_trans. all: eassumption.
  Qed.

  Lemma transfer_reachability b1 b2 m :
    refines_initial b1 b2 m ->
    refines_transition b1 b2 m ->
    forall st1,
      reachable b1 st1 ->
      exists st2, reachable b2 st2 /\ states_match_on m st1 st2.
  Proof.
    intros Hrefines_initial Hrefines_transition st1 Hreachable.
    destruct Hreachable as [init1 [Hvalid_init1 Hinitial1]| init1 st1 [Hvalid_init1 Hinitial1] Hreachable1].
    - edestruct Hrefines_initial as [init2 [Hvalid2 [Hinit2 Hmatch]]]; try eassumption; expect 1.
      clear Hrefines_initial.
      exists init2. auto using ReachableInitial.
    - edestruct Hrefines_initial as [init2 [Hvalid_init2 [Hinit2 Hmatch_init]]]; try eassumption; expect 1.
      clear Hrefines_initial.
      apply clos_trans_tn1 in Hreachable1.
      induction Hreachable1 as [st1 [_ [Hvalid_st1 Hstep1]] | st1 st1' [Hvalid_st1 [Hvalid_st1' Hstep1]]].
      + destruct (Hrefines_transition init1 init2 st1) as [st2 [Hvalid_st2 [Hstep2 Hmatch_st]]];
          try assumption; expect 1.
        exists st2. split.
        * eapply (ReachableFrom _ init2); auto; expect 1.
          apply t_step. eauto.
        * exact Hmatch_st.
      + destruct IHHreachable1 as [st2 [Hreachable_st2 Hmatch_st]].
        assert (Hvalid_st2 : is_valid b2 st2) by auto using reachable_valid.
        destruct (Hrefines_transition st1 st2 st1') as [st2' [Hvalid_st2' [Hstep2 Hmatch_st']]];
          try assumption; expect 1.
        exists st2'. split.
        * eapply reachable_chain.
          -- exact Hreachable_st2.
          -- apply t_step. eauto.
        * exact Hmatch_st'.
  Qed.

  Theorem transfer_safety b1 b2 m :
    refines_initial b1 b2 m ->
    refines_transition b1 b2 m ->
    refines_property b1 b2 m ->
    safe_model b2 -> safe_model b1.
  Proof.
    intros Hinitial Htransition Hproperty Hsafe2 st1 Hreachable1.
    destruct (transfer_reachability b1 b2 m Hinitial Htransition st1 Hreachable1) as [st2 [Hreachable2 Hconsistent]].
    apply (Hproperty st1 st2 Hconsistent).
    - apply reachable_valid. exact Hreachable1.
    - apply reachable_valid. exact Hreachable2.
    - apply Hsafe2. exact Hreachable2.
  Qed.

  Theorem certificate_check_sound orig cert m :
    btor_reset_stratified cert ->
    SMTLib.unsatisfiable (query_init_state_bad cert) ->
    SMTLib.unsatisfiable (query_inductive_violation cert) ->
    SMTLib.unsatisfiable (query_refines_reset orig cert m) ->
    SMTLib.unsatisfiable (query_refines_transition orig cert m) ->
    SMTLib.unsatisfiable (query_refines_property orig cert m) ->
    safe_model orig.
  Proof.
    intros.
    apply (transfer_safety orig cert m).
    - now apply query_refines_reset_correct.
    - now apply query_refines_transition_correct.
    - now apply query_refines_property_correct.
    - now apply inductive_check_correct.
  Qed.

  Print Assumptions certificate_check_sound.
End correctness.

Record certificate_check_queries := {
  certificate_basecase : SMTLib.query;
  certificate_induction : SMTLib.query;
  refinement_properties : SMTLib.query;
  refinement_reset : SMTLib.query;
  refinement_transition : SMTLib.query;
}.

(* Consume the ready operator prefix, then hand the remaining lists back
   to the state scan. *)
Fixpoint consume_reset_operators {env} (vars : list (@ABtor2.stateVar env))
  (resume : forall ops known, option (reset_stratified known vars ops))
  ops known : option (reset_stratified known vars ops) :=
  match ops with
  | [] => resume [] known
  | op :: rest =>
      match opt_dec (~ StrSet.In (ABtor2.operatorName op) known /\ StrSet.Subset (ABtor2.operator_reads op) known) with
      | Some (conj fresh reads) =>
          option_map (reset_stratified_operator known op vars rest fresh reads)
            (consume_reset_operators vars resume rest (StrSet.add (ABtor2.operatorName op) known))
      | None => resume (op :: rest) known
      end
  end.

Fixpoint check_reset_stratified {env} (vars : list (@ABtor2.stateVar env)) :
forall ops known, option (reset_stratified known vars ops) :=
match vars with
| [] => consume_reset_operators [] (fun ops known =>
          match ops with [] => Some (reset_stratified_nil known) | _ :: _ => None end)
| var :: rest => fun ops known =>
    let take_state known ops blocked : option (reset_stratified known (var :: rest) ops) :=
      match opt_dec (~ StrSet.In (ABtor2.stateName var) known /\ StrSet.Subset (ABtor2.state_init_reads var) known) with
      | Some (conj fresh reads) =>
          option_map (reset_stratified_state known var rest ops fresh reads)
            (check_reset_stratified rest ops (StrSet.add (ABtor2.stateName var) known))
      | None => blocked tt
      end in
    (* Once the operator scan stops, this state must be ready to advance. *)
    take_state known ops (fun _ => consume_reset_operators (var :: rest)
      (fun ops known => take_state known ops (fun _ => None)) ops known)
end.

Definition check_btor_reset_stratified b : option (btor_reset_stratified b) :=
  check_reset_stratified (ABtor2.btorStates b) (ABtor2.btorOperators b) StrSet.empty.

Definition get_certificate_check_queries (original certificate : Btor2.Raw.btor) : result certificate_check_queries :=
  let* original' := Btor2.Raw.to_abstract original in
  let* certificate' := Btor2.Raw.to_abstract certificate in
  traceBracket "Check stratification" (opt_to_sum
    "Certificate is not in reset dependency order"%string
    (check_btor_reset_stratified certificate'));;
  let* name_map := construct_name_map original' certificate' in
  ret {|
    certificate_basecase := query_init_state_bad certificate';
    certificate_induction := query_inductive_violation certificate';
    refinement_properties := query_refines_property original' certificate' name_map;
    refinement_reset := query_refines_reset original' certificate' name_map;
    refinement_transition := query_refines_transition original' certificate' name_map;
  |}.
