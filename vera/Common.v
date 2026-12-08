From Stdlib Require Import BinIntDef.
From Stdlib Require Import BinNat.
From Stdlib Require Import BinNums.
From Stdlib Require Import FMapPositive.
From Stdlib Require Import FMaps.
From Stdlib Require Import FSets.
From Stdlib Require Import List.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import ZArith.
From Stdlib Require Import Classical.

From ExtLib Require Import Programming.Show.
From ExtLib Require Import Structures.Maps.
From ExtLib Require Import Structures.Traversable.
From ExtLib Require Import Structures.Applicative.
From ExtLib Require Import Structures.Functor.
(* Just for instances *)
From ExtLib Require Data.Monads.OptionMonad.
From ExtLib Require Data.List.
Import ApplicativeNotation.
Import FunctorNotation.

From Equations Require Import Equations.
From Stdlib Require Import Psatz.
From Stdlib Require Import String.
From Stdlib Require Import Ascii.
From Stdlib Require Import Logic.ProofIrrelevance.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import NArith.

From vera Require Import Tactics.
From vera Require Import Decidable.

Import ListNotations.
Import SigTNotations.

Module CommonNotations.
  Notation "{! x }" := (@exist _ _ x _).
  Notation "{! x | p }" := (@exist _ _ x p).
End CommonNotations.

Variant port_direction := PortIn | PortOut.

Definition is_port_in dir :=
  match dir with
  | PortIn => true
  | _ => false
  end
.

Definition is_port_out dir :=
  match dir with
  | PortOut => true
  | _ => false
  end
.

Definition opt_or {A} (l r : option A) : option A :=
  match l with
  | Some x => Some x
  | None => r
  end
.

Definition opt_def {A} (v : A) (o : option A) : A :=
  match o with
  | Some x => x
  | None => v
  end
.

Definition opt_prop {A} (p : A -> Prop) (o : option A) :=
  match o with
  | Some x => p x
  | None => False
  end.

Instance dec_opt_prop {A P} {o : option A} `{(forall x, DecProp (P x))} : DecProp ( opt_prop P o ).
Proof. destruct o; crush. Qed.

Equations map_opt {A B} (f : A -> option B) (lst : list A) : list B :=
  map_opt f [] := [];
  map_opt f (x :: xs) with f x := {
    | None => map_opt f xs
    | Some x' => x' :: map_opt f xs
  }
.

Definition dupe {A} (x : A) := (x, x).

Module MapExtras(M: FMapInterface.WS).
  Import ListNotations.

  Fixpoint insert_all {A} (l : list (M.key * A)) (m : M.t A) : M.t A :=
    match l with
    | nil => m
    | (k,v)::xs => M.add k v (insert_all xs m)
    end
  .

  Definition from_list {A} (l : list (M.key * A)) : M.t A :=
    insert_all l (M.empty A)
  .

  Definition combine {A} (l r : M.t A) : M.t A := M.map2 opt_or l r.

  Definition union_both {A B} (l : M.t A) (r : M.t B)
    : M.t (option A * option B) :=
    M.map2
      (fun lv rv =>
         match lv, rv with
         | None, None => None
         | _, _ => Some (lv, rv)
         end)
      l r.
End MapExtras.

Module StrMap.
  Include FMapList.Make(String_as_OT).
  Include FMapFacts.Facts.
  Include MapExtras.
End StrMap.

Equations opt_or_else : forall {A}, option A -> A -> A :=
  opt_or_else (Some x) _ := x;
  opt_or_else None o := o.

Lemma map_injective {A B} : forall (f : A -> B) (l1 l2 : list A),
    (forall x y, f x = f y -> x = y) ->
    map f l1 = map f l2 ->
    l1 = l2.
Proof.
  intros *. generalize dependent l1.
  induction l2; intros * Hinj Hmap.
  - simpl in *.
    eauto using map_eq_nil.
  - destruct l1; simpl in *; try discriminate.
    inv Hmap.
    f_equal.
    + eapply Hinj. assumption.
    + eapply IHl2; assumption.
Qed.

Lemma mapT_list_option_length {A B} (f : A -> option B) (l : list A) :
  forall (l' : list B), mapT f l = Some l' ->
                   List.length l = List.length l'.
Proof.
  induction l; intros; cbn in *; try solve_by_inverts 2%nat.
  autodestruct_eqn E. cbn. eauto.
Qed.

Equations map2 {A B C} : (A -> B -> C) -> list A -> list B -> list C :=
  map2 f (hd_a :: tl_a) (hd_b :: tl_b) := f hd_a hd_b :: map2 f tl_a tl_b;
  map2 f nil _ := nil;
  map2 f _ nil := nil.

Lemma map2_length {A B C} (f : A -> B -> C) l1 l2 : List.length (map2 f l1 l2) = min (List.length l1) (List.length l2).
Proof. funelim (map2 f l1 l2); simp map2; simpl; crush. Qed.

Fixpoint N_sum_rec (acc : N) (l : list N) : N :=
  match l with
  | [] => acc
  | (x :: xs) => N_sum_rec (x + acc) xs
  end.

Definition N_sum := N_sum_rec 0%N.

Lemma N_sum_rec_order acc l : N_sum_rec acc l = (acc + N_sum_rec 0 l)%N.
Proof.
  revert acc.
  induction l; intros acc; simpl.
  all: rewrite ! N.add_0_r.
  - reflexivity.
  - rewrite IHl with (acc:=a).
    rewrite IHl with (acc:=(a + acc)%N).
    lia.
Qed.

Lemma N_sum_rec_app acc l1 l2 : N_sum_rec acc (l1 ++ l2) = N_sum_rec (N_sum_rec acc l1) l2.
Proof.
  revert acc l2.
  induction l1.
  all: intros acc l2.
  all: simpl.
  - reflexivity.
  - apply IHl1.
Qed.

Lemma N_sum_app l1 l2 : N_sum (l1 ++ l2) = (N_sum l1 + N_sum l2)%N.
Proof.
  unfold N_sum. rewrite N_sum_rec_app.
  revert l2.
  induction l1.
  all: intros l2.
  all: simpl; simp N_sum; simpl.
  - reflexivity.
  - simp N_sum_rec.
    rewrite N.add_0_r.
    rewrite ! N_sum_rec_order with (acc:=a).
    apply N_sum_rec_order.
Qed.

Definition disjoint {A} (l r : list A) : Prop :=
  Forall (fun x => ~ In x r) l.

Lemma disjoint_elim_l A (l r : list A) :
  Forall (fun x => ~ In x r) l ->
  disjoint l r.
Proof. trivial. Qed.

Lemma disjoint_elim_r A (l r : list A) :
  Forall (fun x => ~ In x l) r ->
  disjoint l r.
Proof. unfold disjoint. rewrite ! Forall_forall. crush. Qed.

Lemma disjoint_l_intro A (l r : list A) : forall x,
  disjoint l r ->
  In x l ->
  ~ In x r.
Proof. unfold disjoint. setoid_rewrite Forall_forall. firstorder. Qed.

Lemma disjoint_r_intro A (l r : list A) : forall x,
  disjoint l r ->
  In x r ->
  ~ In x l.
Proof. unfold disjoint. setoid_rewrite Forall_forall. firstorder. Qed.

Lemma disjoint_app_l {A} (l1 l2 l3 : list A):
  disjoint (l1 ++ l2) l3 ->
  disjoint l1 l3.
Proof.
  unfold disjoint.
  rewrite ! List.Forall_app.
  crush.
Qed.

Lemma disjoint_app_r {A} (l1 l2 l3 : list A):
  disjoint (l1 ++ l2) l3 ->
  disjoint l2 l3.
Proof.
  unfold disjoint.
  rewrite ! List.Forall_app.
  crush.
Qed.

Lemma disjoint_app {A} (l1 l2 l3 : list A):
  disjoint (l1 ++ l2) l3 ->
  disjoint l1 l3 /\ disjoint l2 l3.
Proof.
  unfold disjoint.
  rewrite ! List.Forall_app.
  crush.
Qed.

Lemma disjoint_sym {A} (l1 l2 : list A):
  disjoint l1 l2 ->
  disjoint l2 l1.
Proof.
  unfold disjoint.
  rewrite ! List.Forall_forall.
  crush.
Qed.

Lemma disjoint_sym_iff {A} (l1 l2 : list A):
  disjoint l1 l2 <-> disjoint l2 l1.
Proof.
  unfold disjoint.
  rewrite ! List.Forall_forall.
  crush.
Qed.

(* Checking that typeclasses eauto can indeed figure out DecProp (disjoint l r) *)
Goal (forall (l r : list nat), DecProp (disjoint l r)). typeclasses eauto. Qed.

Definition list_subset {A} (sub sup : list A) : Prop :=
  Forall (fun x => In x sup) sub.

Ltac propertize_lists1 H :=
  match type of H with
  | list_subset _ _ =>
    unfold list_subset in H; rewrite Forall_forall in H
  end.

Ltac propertize_lists :=
  repeat match goal with
         | [ H : _ |- _ ] => propertize_lists1 H
         | [ |- list_subset _ _ ] => unfold list_subset; rewrite Forall_forall
         end.

Lemma list_subset_refl {A} (l : list A) :
  list_subset l l .
Proof. unfold list_subset. rewrite ! List.Forall_forall. crush. Qed.

Lemma list_subset_trans {A} (l1 l2 l3 : list A) :
  list_subset l1 l2 -> list_subset l2 l3 -> list_subset l1 l3.
Proof. unfold list_subset. rewrite ! List.Forall_forall. crush. Qed.

Add Parametric Relation A :
  (list A) list_subset
  reflexivity proved by list_subset_refl
  transitivity proved by list_subset_trans
  as list_subset_rel.

Global Instance Proper_list_subset_in A :
  Proper (eq ==> list_subset ==> Basics.impl) (@In A).
Proof.
  repeat intro. subst.
  unfold list_subset in *.
  rewrite List.Forall_forall in *.
  auto.
Qed.

Global Instance Proper_list_subset_disjoint A :
  Proper (list_subset --> list_subset --> Basics.impl) (@disjoint A).
Proof.
  intros ? ? Hsub1 ? ? Hsub2 Hin. subst.
  unfold Basics.flip, list_subset, disjoint in *.
  rewrite ! Forall_forall in *.
  crush.
Qed.

Lemma list_subset_app_r A (l1 l2 : list A) :
  list_subset l1 (l1 ++ l2).
Proof.
 unfold list_subset. rewrite ! Forall_forall. setoid_rewrite in_app_iff.
 crush.
Qed.

Lemma list_subset_app_l A (l1 l2 : list A) :
  list_subset l1 (l2 ++ l1).
Proof.
 unfold list_subset. rewrite ! Forall_forall. setoid_rewrite in_app_iff.
 crush.
Qed.

Lemma list_subset_app A (l1 l2 l3 : list A) :
  list_subset (l1 ++ l2) l3 <->
    (list_subset l1 l3 /\ list_subset l2 l3).
Proof.
 unfold list_subset. rewrite ! Forall_forall. setoid_rewrite in_app_iff.
 crush.
Qed.

Ltac unpack_list_subset :=
  repeat match goal with
  | [ H : list_subset (_ ++ _) _ |- _ ] =>
    apply list_subset_app in H; destruct H
  end.

Add Parametric Relation A :
  (list A) disjoint
  symmetry proved by disjoint_sym
  as disjoint_rel.

Add Parametric Morphism A : (@disjoint A)
  with signature (@Permutation A) ==> (@Permutation A) ==> iff
  as disjoint_permute.
Proof.
  unfold Proper, "==>", disjoint.
  setoid_rewrite List.Forall_forall.
  intros l1 l1' Hpermute1 l2 l2' Hpermute2.
  split; intros H x Hin1 Hin2.
  - eapply H.
    + eapply Permutation_in.
      * symmetry. eassumption.
      * eassumption.
    + eapply Permutation_in.
      * symmetry. eassumption.
      * eassumption.
  - eapply H.
    + eapply Permutation_in.
      * eassumption.
      * eassumption.
    + eapply Permutation_in.
      * eassumption.
      * eassumption.
Qed.

Add Parametric Morphism A : (@list_subset A)
  with signature (@Permutation A) ==> (@Permutation A) ==> iff
  as list_subset_permute.
Proof.
  unfold Proper, "==>", disjoint.
  setoid_rewrite List.Forall_forall.
  intros l1 l1' Hpermute1 l2 l2' Hpermute2.
  setoid_rewrite Hpermute1.
  setoid_rewrite Hpermute2.
  reflexivity.
Qed.

Add Parametric Morphism A : (@disjoint A)
  with signature list_subset --> list_subset --> Basics.impl
  as disjoint_subset.
Proof.
  unfold Basics.impl.
  unfold Proper, "==>", disjoint.
  setoid_rewrite List.Forall_forall.
  crush.
Qed.

(* Checking that typeclasses eauto can indeed figure out DecProp (list_subset l r) *)

Goal (forall (sub sup : list nat), DecProp (list_subset sub sup)). typeclasses eauto. Qed.

Lemma removelast_cons_length {A} (a : A) (l : list A) :
  List.length (List.removelast (a :: l)) = List.length l.
Proof. induction l; crush. Qed.

Lemma map_removelast {A B} (f : A -> B) (l : list A) :
  List.map f (List.removelast l) = List.removelast (List.map f l).
Proof.
  induction l; simpl; [reflexivity|].
  destruct l; simpl in *; [reflexivity|].
  now rewrite IHl.
Qed.

Lemma Nat2N_inj_le : forall n m, (N.of_nat n <= N.of_nat m)%N <-> n <= m.
Proof. lia. Qed.

Lemma Nat2N_inj_lt : forall n m, (N.of_nat n < N.of_nat m)%N <-> n < m.
Proof. lia. Qed.

Lemma N2Nat_inj_le : forall n m, (N.to_nat n <= N.to_nat m) <-> (n <= m)%N.
Proof. lia. Qed.

Lemma N2Nat_inj_lt : forall n m, (N.to_nat n < N.to_nat m) <-> (n < m)%N.
Proof. lia. Qed.

Hint Rewrite <- Nat2N.inj_add Nat2N.inj_mul Nat2N.inj_sub Nat2N.inj_min Nat2N.inj_max : N_to_nat.
Hint Rewrite N2Nat.id Nat2N.id : N_to_nat.

Ltac N_to_nat :=
  repeat match goal with
         | [ x : N |- _ ] =>
	 let Heqx := fresh "Heq" in
	 let x_temp := fresh x in
	 remember (N.to_nat x) as x_temp eqn:Heqx;
	 apply (f_equal N.of_nat) in Heqx;
	 rewrite N2Nat.id in Heqx;
	 rewrite <- Heqx in *;
	 clear x Heqx;
	 rename x_temp into x
	 end;
  autorewrite with N_to_nat in *;
  repeat match goal with
         | [ H : (_ <= _)%N |- _ ] => apply Nat2N_inj_le in H
         | [ H : (_ < _)%N |- _ ] => apply Nat2N_inj_lt in H
         | [ |- (_ <= _)%N ] => apply N2Nat_inj_le
         | [ |- (_ < _)%N ] => apply N2Nat_inj_lt
	 | _ => progress ( autorewrite with N_to_nat in * )
  end.

Ltac destruct_mins := 
    repeat match goal with
           | [ |- context[N.min ?l ?r] ] =>
	     let Heqmin := fresh "Heqmin" in (
	       destruct (N.min_spec l r) as [[? Heqmin]|[? Heqmin]];
	       rewrite Heqmin in *;
	       clear Heqmin;
	       try lia
	     )
           | [ H : context[N.min ?l ?r] |- _ ] =>
	     let Heqmin := fresh "Heqmin" in (
	       destruct (N.min_spec l r) as [[? Heqmin]|[? Heqmin]];
	       rewrite Heqmin in *;
	       clear Heqmin;
	       try lia
	     )
           | [ |- context[Nat.min ?l ?r] ] =>
	     let Heqmin := fresh "Heqmin" in (
	       destruct (Nat.min_spec l r) as [[? Heqmin]|[? Heqmin]];
	       rewrite Heqmin in *;
	       clear Heqmin;
	       try lia
	     )
           | [ H : context[Nat.min ?l ?r] |- _ ] =>
	     let Heqmin := fresh "Heqmin" in (
	       destruct (Nat.min_spec l r) as [[? Heqmin]|[? Heqmin]];
	       rewrite Heqmin in *;
	       clear Heqmin;
	       try lia
	     )
	   end.

Hint Rewrite
  N.leb_le N.leb_gt
  Nat.leb_le Nat.leb_gt
  : kill_bools.

Ltac kill_bools := autorewrite with kill_bools in *.

Lemma NoDup_app_iff A (l1 l2 : list A) :
  NoDup (l1 ++ l2) <-> (NoDup l1 /\ NoDup l2 /\ disjoint l1 l2).
Proof.
  revert l2.
  induction l1; split; intros; repeat split.
  - constructor.
  - assumption.
  - constructor.
  - crush.
  - eapply NoDup_app_remove_r. eassumption.
  - eapply NoDup_app_remove_l. eassumption.
  - simpl in H. inv H.
    eapply IHl1 in H3. decompose record H3. clear H3.
    setoid_rewrite in_app_iff in H2.
    constructor; crush.
  - decompose record H. clear H.
    inv H0. inv H3. simpl. constructor.
    + rewrite in_app_iff. crush.
    + rewrite Forall_forall in H6.
      apply NoDup_app; eassumption.
Qed.

Lemma disjoint_app_iff {A} (l1 l2 l3 : list A):
  disjoint (l1 ++ l2) l3 <->
  disjoint l1 l3 /\ disjoint l2 l3.
Proof.
  unfold disjoint.
  rewrite ! Forall_app, ! Forall_forall.
  crush.
Qed.

Ltac disjoint_saturate :=
  repeat match goal with
         | [ H : disjoint (_ :: ?l1) ?l2 |- _ ] =>
	   inv H; fold (disjoint l1 l2) in *
         | [ H : disjoint ?l2 (_ :: ?l1) |- _ ] =>
	   symmetry in H;
	   inv H; fold (disjoint l1 l2) in *
         | [ H : disjoint (_ ++ _) _ |- _ ] =>
           rewrite ! disjoint_app_iff in H;
           decompose record H;
           clear H
         | [ H : disjoint _ (_ ++ _) |- _ ] =>
           symmetry in H;
           rewrite ! disjoint_app_iff in H;
           decompose record H;
           clear H
         | [ H : NoDup (_ ++ _) |- _ ] =>
           apply NoDup_app_iff in H;
           decompose record H;
           clear H
         | [ H : NoDup (_ :: _) |- _ ] =>
           inv H
         | [ H : NoDup [] |- _ ] =>
           clear H
         | [ H : Forall _ [] |- _ ] => clear H
         | [ H : ~ (In _ []) |- _ ] => clear H
         | [ H : ~ (In _ (_ ++ _)) |- _ ] => rewrite in_app_iff in H
         | [ H : ~ (In _ (_ :: _)) |- _ ] => apply not_in_cons in H; destruct H
         | [ H : ~ (_ \/ _) |- _ ] => apply not_or_and in H; destruct H
         end.

Definition opt_to_sum {E A} (e: E) (o : option A) : E + A :=
  match o with
  | None => inl e
  | Some a => inr a
  end.

Global Instance N_Show : Show N := {
  show n := show (N.to_nat n)
}.

Global Instance positive_Show : Show positive := {
  show n := show (Pos.to_nat n)
}.

Definition newline : string := String "010" EmptyString.

(* Debug tracing — computes to identity in proofs, extracts to Printf *)
Definition traceBracket_ {A : Type} (_msg : string) (x : unit -> A) : A := x tt.
Arguments traceBracket_ / _ _.

Notation traceBracket msg x := (traceBracket_ msg (fun tt => x)).

Definition trace_ {A : Type} (_msg : string) (x : unit -> A) : A := x tt.
Arguments trace_ / _ _.

Notation trace msg x := (trace_ msg (fun tt => x)).

Definition result := sum string.


From Stdlib Require Import MSets Morphisms.
From Stdlib Require OrdersEx.

Module Type UsualWSets.
  Declare Module E : UsualDecidableType.
  Include WSetsOn E.
End UsualWSets.

Module Type UsualWSetsWithDisjoint.
  Include UsualWSets.
  Parameter disjoint : t -> t -> bool.
  Parameter disjoint_spec : forall a b,
    disjoint a b = true <-> Empty (inter a b).
End UsualWSetsWithDisjoint.

Module MySet(Import S : UsualWSetsWithDisjoint).
  Module Facts := MSetFacts.WFactsOn E S.
  Module Dec := MSetDecide.WDecideOn E S.
  Module Props := MSetProperties.WPropertiesOn E S.
  Import Facts.
  Import Dec.
  Import Props.
  Definition Disjoint (a b : t) : Prop := Empty (inter a b).

  Opaque disjoint.

  Global Instance Disjoint_m : Proper (Equal ==> Equal ==> iff) Disjoint.
  Proof.
    unfold Disjoint.
    intros x y Hxy a b Hab.
    setoid_rewrite <- Hxy.
    setoid_rewrite <- Hab.
    reflexivity.
  Qed.

  Global Instance disjoint_m : Proper (Equal ==> Equal ==> Logic.eq) disjoint.
  Proof.
    intros x y Hxy a b Hab.
    destruct (disjoint x a) eqn:Exa; destruct (disjoint y b) eqn:Eyb; auto.
    - apply disjoint_spec in Exa. rewrite Hxy, Hab in Exa.
      apply disjoint_spec in Exa. congruence.
    - apply disjoint_spec in Eyb. rewrite <- Hxy, <- Hab in Eyb.
      apply disjoint_spec in Eyb. congruence.
  Qed.

  Global Instance Disjoint_subset_m :
    Proper
      (Subset ==> Subset ==> Basics.flip Basics.impl)
      Disjoint.
  Proof.
    unfold Disjoint, Empty, Subset.
    intros left left' Hleft right right' Hright Hdisjoint elt Helt.
    apply inter_spec in Helt.
    apply (Hdisjoint elt).
    apply inter_spec.
    destruct Helt as [Hinleft Hinright].
    split; [apply Hleft | apply Hright]; assumption.
  Qed.

  Global Instance Disjoint_subset_m_flip :
    Proper
      (Subset --> Subset --> Basics.impl)
      Disjoint.
  Proof.
    unfold Basics.flip.
    intros left left' Hleft right right' Hright Hdisjoint.
    eapply Disjoint_subset_m; eassumption.
  Qed.

  Lemma Disjoint_sym a b : Disjoint a b -> Disjoint b a.
  Proof. unfold Disjoint. fsetdec. Qed.

  Add Parametric Relation : t Disjoint
    symmetry proved by Disjoint_sym
    as Disjoint_rel.

  Global Instance dec_vs_Empty (a : t) : DecProp (Empty a).
  Proof.
    destruct (is_empty a) eqn:Eq.
    - left.
      now apply is_empty_spec.
    - right. intros contra.
      apply is_empty_spec in contra.
      congruence.
  Qed.

  Global Instance dec_vs_In (v : E.t) (a : t) : DecProp (In v a).
  Proof.
    destruct (mem v a) eqn:Eq.
    - left. now apply mem_spec.
    - right. intros contra. apply mem_spec in contra.
      congruence.
  Qed.

  Global Instance dec_vs_disjoint (a b : t) : DecProp (Disjoint a b).
  Proof.
    destruct (disjoint a b) eqn:Eq.
    - left. now apply disjoint_spec.
    - right. intros contra. apply disjoint_spec in contra.
      congruence.
  Qed.

  Global Instance dec_vs_subset (a b : t) : DecProp (Subset a b).
  Proof.
    destruct (subset a b) eqn:Eq.
    - left. now apply subset_spec.
    - right. intros contra. apply subset_spec in contra.
      congruence.
  Qed.

  Global Instance dec_vs_Equal (a b : t) : DecProp (Equal a b).
  Proof.
    destruct (equal a b) eqn:Eq.
    - left. now apply equal_spec.
    - right. intros contra. apply equal_spec in contra.
      congruence.
  Qed.

  Definition of_list (l : list E.t) := fold_left (Basics.flip add) l empty.

  Lemma In_of_list_helper {a s l} :
    (List.In a l \/ In a s) ->
    In a (fold_left (Basics.flip add) l s).
  Proof.
    unfold Basics.flip.
    revert a s.
    induction l; intros *.
    - intros [[]|H]. assumption.
    - intros [[H|H]|H]; simpl.
      + subst. apply IHl. right. fsetdec.
      + apply IHl. left. assumption.
      + apply IHl. fsetdec.
  Qed.

  Lemma In_of_list_helper2 {a s l} :
    In a (fold_left (Basics.flip add) l s) ->
    (List.In a l \/ In a s).
  Proof.
    unfold Basics.flip.
    revert a s.
    induction l; intros * H; [solve [auto]|].
    simpl in H.
    apply IHl in H. clear IHl. destruct H.
    - left. right. exact H.
    - destruct (E.eq_dec a0 a) as [e|e].
      + left. left. symmetry. exact e.
      + right. fsetdec.
  Qed.

  Lemma In_of_list {a l} :
    In a (of_list l) <-> List.In a l.
  Proof.
    unfold of_list.
    split; intros.
    - apply In_of_list_helper2 in H.
      destruct H.
      + assumption.
      + fsetdec.
    - apply In_of_list_helper.
      left. assumption.
  Qed.

  Lemma of_list_nil :
    Equal (of_list nil) empty.
  Proof.
    unfold Equal.
    setoid_rewrite In_of_list.
    setoid_rewrite empty_iff.
    split; inversion 1.
  Qed.

  Lemma of_list_cons {x l} :
    Equal (of_list (x :: l)) (add x (of_list l)).
  Proof.
    unfold Equal.
    split; intros H.
    - rewrite In_of_list in H.
      destruct H.
      + subst. fsetdec.
      + rewrite <- In_of_list in H.
        fsetdec.
    - rewrite In_of_list.
      destruct (E.eq_dec a x) as [e|e].
      + left. symmetry. exact e.
      + right.
        rewrite <- In_of_list.
        fsetdec.
  Qed.

  Lemma of_list_app {l1 l2} :
    Equal (of_list (l1 ++ l2)) (union (of_list l1) (of_list l2)).
  Proof. intro x. now rewrite union_spec, !In_of_list, in_app_iff. Qed.

  Lemma subset_of_list {l1 l2} :
    list_subset l1 l2 ->
    Subset (of_list l1) (of_list l2).
  Proof.
    revert l2. induction l1; intros l2 Hsub.
    - inv Hsub. fsetdec.
    - inv Hsub. fold (list_subset l1 l2) in *.
      rewrite of_list_cons.
      insterU IHl1.
      apply In_of_list in H1.
      fsetdec.
  Qed.

  Global Instance of_list_subset :
    Proper
      (@list_subset E.t ==> Subset)
      of_list.
  Proof. intros l1 l2 Hsub. now apply subset_of_list. Qed.

  Lemma disjoint_of_list {l1 l2} :
    Common.disjoint l1 l2 ->
    Disjoint (of_list l1) (of_list l2).
  Proof.
    unfold Disjoint.
    induction 1.
    - rewrite of_list_nil.
      fsetdec.
    - rewrite of_list_cons.
      rewrite <- In_of_list in H.
      fsetdec.
  Qed.

  Lemma subset_singleton_iff x s : Subset (singleton x) s <-> In x s.
  Proof. split; fsetdec. Qed.

  Definition union_all (sets : list t) : t :=
    List.fold_right union empty sets.

  Lemma union_all_fold_symmetric sets :
    forall acc, Equal (fold_left union sets acc) (fold_right union acc sets).
  Proof.
    induction sets; intros; [reflexivity|].
    simpl. rewrite IHsets. clear IHsets. revert a acc.
    induction sets; intros; simpl.
    - fsetdec.
    - rewrite IHsets. fsetdec.
  Qed.

  Lemma union_all_spec sets x :
    In x (union_all sets) <-> exists s, List.In s sets /\ In x s.
  Proof.
    unfold union_all.
    induction sets as [|s sets IH]; cbn [List.fold_right List.In].
    - rewrite empty_iff. firstorder.
    - rewrite union_spec, IH. firstorder subst; auto.
  Qed.

  Lemma union_all_nil : Equal (union_all nil) empty.
  Proof. reflexivity. Qed.

  Lemma union_all_cons s sets :
    Equal (union_all (s :: sets)) (union s (union_all sets)).
  Proof. reflexivity. Qed.

  Lemma union_all_app xs ys :
    Equal (union_all (xs ++ ys)) (union (union_all xs) (union_all ys)).
  Proof.
    induction xs as [|s xs IH]; simpl app.
    - rewrite union_all_nil. fsetdec.
    - rewrite !union_all_cons, IH. fsetdec.
  Qed.

  Lemma union_all_member s sets : List.In s sets -> Subset s (union_all sets).
  Proof. intros Hin x Hx. apply union_all_spec. now exists s. Qed.

  Ltac setify_lists :=
    rewrite <- ?In_of_list in *;
    repeat match goal with
    | H : context[of_list (map ?f (?x :: ?xs))] |- _ =>
      change (map f (x :: xs)) with (f x :: map f xs) in H
    | H : @Common.disjoint E.t _ _ |- _ => apply disjoint_of_list in H
    end;
    rewrite ?of_list_cons in *; rewrite ?of_list_app in *.

  Ltac setdec :=
    repeat match goal with
    | H : List.In ?x ?xs |- context[of_list (map ?f ?xs)] =>
      learn (in_map f xs x H)
    | H : List.In ?x ?xs |- context[union_all (map ?f ?xs)] =>
      learn (in_map f xs x H)
    | H : @List.In t ?s ?sets |- _ => learn (union_all_member s sets H)
    end;
    setify_lists;
    repeat first [progress rewrite ?union_all_app in *
                 |progress rewrite ?union_all_cons in *
                 |progress rewrite ?union_all_nil in *];
    unfold Disjoint in *;
    (* setdec can't handle Subset under binders, so we simplify some special cases.
       (Mostly used for the (~ Subset _ _) case)
    *)
    repeat match goal with
           | H : context[Subset (singleton _) _] |- _ => setoid_rewrite subset_singleton_iff in H
           | |- context[Subset (singleton _) _] => setoid_rewrite subset_singleton_iff
     end;
    fsetdec.
End MySet.

Module StrSet.
  Include MSetList.Make(OrdersEx.String_as_OT).
  Definition disjoint (a b : t) := is_empty (inter a b).
  Lemma disjoint_spec a b : disjoint a b = true <-> Empty (inter a b).
  Proof. unfold disjoint. apply is_empty_spec. Qed.
  Include MySet.

  (* Existing callers use the implication-style set facts. *)
  Definition subset_1 := @Facts.subset_1.
  Definition subset_2 := @Facts.subset_2.
  Definition add_3 := @Facts.add_3.
  Definition union_2 := @Facts.union_2.
  Definition union_3 := @Facts.union_3.
  Definition singleton_2 := @Facts.singleton_2.
  Definition empty_1 : Empty empty := empty_spec.
  Arguments empty_1 {_} _.
End StrSet.
