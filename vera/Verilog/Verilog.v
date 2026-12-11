From Stdlib Require Import String.
From Stdlib Require Import ZArith.
From Stdlib Require Import BinNums.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import ProofIrrelevance.
From Stdlib Require Import Structures.Orders.
From Stdlib Require Import Structures.OrdersEx.
From Stdlib Require Import Structures.OrdersAlt.
From Stdlib Require Import RelationPairs.
From Stdlib Require MSets.
From Stdlib Require Import FMapAVL.
From Stdlib Require Import FMapFacts.
From Stdlib Require Import MSetInterface.

From ExtLib Require Import Programming.Show.
From ExtLib Require Import Structures.Monads.
From ExtLib Require Import Data.Monads.EitherMonad.
From ExtLib Require Import Structures.MonadExc.
From ExtLib Require Import Structures.Monads.
From ExtLib Require Import Structures.Traversable.
From ExtLib Require Import Data.List.

From vera Require Import Common.
From vera Require Import Tactics.
From vera Require Import Bitvector.
From vera Require Import Decidable.
Import (notations) Bitvector.RawBV.
From vera Require Import Variables.

From Stdlib Require Import List Sorting.Permutation.
From Stdlib Require Arith Lia Program.
From Stdlib Require Import Structures.Equalities.
From Stdlib Require Arith.PeanoNat.
From Equations Require Import Equations.

Import ListNotations.
Import MonadLetNotation.
Import SigTNotations.
Import EqNotations.
Local Open Scope monad_scope.

#[global]
Declare Scope verilog_scope.

#[global]
Delimit Scope verilog_scope with verilog.

Local Open Scope verilog_scope.

Arguments N.add _ _ : simpl never.
Arguments N.sub _ _ : simpl never.

Module Notations.
  Import LocationSet.
  Infix "∪" := union (at level 20, right associativity) : verilog_scope.
  Infix "∩" := inter (at level 20, right associativity) : verilog_scope.
  Infix "⊆" := Subset (at level 20, right associativity) : verilog_scope.
  Infix "∈" := In (at level 20, right associativity) : verilog_scope.
  Notation "{ }" := empty : verilog_scope.
  Notation "{ v }" := (singleton v) : verilog_scope.
End Notations.

Import Notations.

Module VerilogCommon.
  Variant arithmeticop :=
    | ArithmeticPlus (* '+' *)
    | ArithmeticMinus (* '-' *)
    | ArithmeticStar (* '*' *)
    | ArithmeticSlash (* '/' *)
    | ArithmeticPercent (* '%' *)
    (* | BinaryExponent (* '**' *) *)
    .

Variant bitwiseop :=
    | BinaryBitwiseAnd (* '&' *)
    | BinaryBitwiseOr (* '|' *)
    | BinaryBitwiseXor (* '^' *)
  .

  Variant logicalop :=
    | EqualsEquals (* '==' *)
    (* | EqualsEqualsEquals (\* '===' *\) *)
    (* | GreaterThan (\* '>' *\) *)
    (* | GreaterThanEqual (\* '>=' *\) *)
    (* | LessThan (\* '<' *\) *)
    (* | LessThanEqual (\* '<=' *\) *)
    | LogicalAnd (* '&&' *)
    (* | LogicalEquivalence (\* '<->' *\) *)
    (* | LogicalImplication (\* '->' *\) *)
    | LogicalOr (* '||' *)
    | NotEquals (* '!=' *)
    (* | NotEqualsEquals (\* '!==' *\) *)
    (* | WildcardEqual (\* '==?' *\) *)
    (* | WildcardNotEqual (\* '!=?' *\) *)
    (* | XNor (\* '^~', '~^' *\) *)
  .

  Variant shiftop :=
    | BinaryShiftRight (* '>>' *)
    | BinaryShiftLeft (* '<<' *)
    (* | BinaryShiftRightArithmetic (* '>>>' *) *)
    | BinaryShiftLeftArithmetic (* '<<<' *)
  .

  Variant unaryop :=
    | UnaryPlus (* +  *)
    (* | UnaryMinus (* -  *) *)
    | UnaryNot (* ~  *)
    | UnaryLogicalNot (* !  *)
    | UnaryReduceAnd (* &  *)
    (* | UnaryReduce... (* ~  *) *)
    (* | UnaryReduce... (* &  *) *)
    (* | UnaryReduce... (* ~& *) *)
    (* | UnaryReduce... (* |  *) *)
    (* | UnaryReduce... (* ~| *) *)
    (* | UnaryReduce... (* ^  *) *)
    (* | UnaryReduce... (* ~^ *) *)
    (* | UnaryReduce... (* ^~ *) *)
  .

  Definition unaryop_result (op : unaryop) (w : positive) : positive :=
    match op with
    | UnaryPlus => w
    | UnaryNot => w
    | UnaryLogicalNot => 1
    | UnaryReduceAnd => 1
    end.

  Variant vector_declaration :=
    | Scalar
    | Vector (msb : N) (lsb : N).

  Equations vector_declaration_width : vector_declaration -> positive :=
    vector_declaration_width Scalar := 1%positive ;
    vector_declaration_width (Vector hi lo) := N.succ_pos (N.max hi lo - N.min hi lo).

  Lemma vector_declaration_width_gt v : (Npos (vector_declaration_width v) > 0)%N.
  Proof. funelim (vector_declaration_width v); lia. Qed.

  Variant StorageType := Reg | Wire.

  Record variable_declaration :=
    MkVariableDeclaration
      { varDeclPort : option port_direction
      ; varDeclVectorDeclaration : vector_declaration
      ; varDeclStorageType : StorageType
      ; varDeclName : string
      }.

  Definition varDeclWidth (v : variable_declaration) : positive := vector_declaration_width (varDeclVectorDeclaration v).

  Definition name := string.

  Definition variable_of_decl (decl : variable_declaration) : Var.t :=
    {| Var.varName := varDeclName decl
    ; Var.varType := varDeclWidth decl
    |}.

  Equations inputs_of_decls : list variable_declaration -> list Var.t := {
    | [] => []
    | d::ds with varDeclPort d => {
      | Some PortIn => variable_of_decl d :: inputs_of_decls ds
      | _ => inputs_of_decls ds
    }
  }.

  Equations outputs_of_decls : list variable_declaration -> list Var.t := {
    | [] => []
    | d::ds with varDeclPort d => {
      | Some PortOut => variable_of_decl d :: outputs_of_decls ds
      | _ => outputs_of_decls ds
    }
  }.

  Section show.
    Local Open Scope string.
    Import ShowNotation.

    Global Instance variable_declaration_Show : Show variable_declaration :=
      { show d :=
          (match varDeclPort d with None => "" | Some PortIn => "input " | Some PortOut => "output " end) ++
          varDeclName d ++
          (match varDeclVectorDeclaration d with Scalar => ""
                                               | Vector msb lsb => "[" ++ to_string msb ++ ":" ++ to_string lsb ++ "]" end)
      }.

    Global Instance arithmeticop_Show : Show arithmeticop :=
      { show u :=
          match u with
          | ArithmeticPlus => "+"
          | ArithmeticMinus => "-"
          | ArithmeticStar => "*"
          | ArithmeticSlash => "/"
          | ArithmeticPercent => "%"
          (* | BinaryExponent => "**" *)
          end
      }.

    Global Instance logicalop_Show : Show logicalop :=
      { show u :=
          match u with
          | EqualsEquals => "=="
          | NotEquals => "!="
          | LogicalAnd => "&&"
          | LogicalOr => "||"
          end
      }.

    Global Instance shiftop_Show : Show shiftop :=
      { show u :=
          match u with
          | BinaryShiftRight => ">>"
          | BinaryShiftLeft => "<<"
          (* | BinaryShiftRightArithmetic => ">>>" *)
          | BinaryShiftLeftArithmetic => "<<<"
          end
      }.

    Global Instance bitwiseop_Show : Show bitwiseop :=
      { show u :=
          match u with
          | BinaryBitwiseAnd => "&"
          | BinaryBitwiseOr => "|"
          | BinaryBitwiseXor => "^"
          end
      }.

    Global Instance unaryop_Show : Show unaryop :=
      { show u :=
          match u with
          | UnaryPlus => "+"
          | UnaryNot => "~"
          | UnaryLogicalNot => "!"
          | UnaryReduceAnd => "&"
          (* | UnaryMinus => "-" *)
          end
      }.
  End show.

End VerilogCommon.

Module Verilog.
  Include VerilogCommon.

  Inductive type :=
  (* | Array (width : positive) (element : type) *)
  | Logic (width : positive).

  #[global] Instance dec_eq_type (x y : type) : DecProp (x = y) := mk_dec_eq.

  Definition environment := name -> option type.

  Implicit Types (env : environment).
  Existing Class environment.

  Definition var_valid env var := env (Var.varName var) = Some (Logic (Var.varType var)).

  #[global] Instance dec_var_valid env var : DecProp (var_valid env var) :=
    dec_eq_opt _ _.

  (* Definition static_value {w} (expr : Verilog.expression w) : option (BV.bitvector w) :=
   *   match expr with
   *   | Verilog.IntegerLiteral _ val => Some val
   *   | _ => None
   *   end.
   * 
   * Definition statically_in_bounds {w} (max_val : N) (expr : Verilog.expression w) : Prop :=
   *   opt_prop (fun v => (BV.to_N v) < max_val)%N (static_value expr) \/ ((2 ^ w) < max_val)%N. *)

  (* Need to use these in the definition of expression below, but it created a cycle.
     Can we define mutually inductive/recursive datatypes/functions?
     We should probably define it as an inductive instead

     Inductive statically_in_bounds (max_val : N) (expr : Verilog.expresssion w) : Prop
     | statically_in_bounds_size :
       (2 ^ w < max_val)%N -> statically_in_bounds max_val expr
     | statically_in_bounds_constant :
       (BV.to_N bv < max_val)%N -> statically_in_bounds max_val (IntegerLiteral w bv)

     but how to define this mutually with expression? if I just add it in a `with` clause I get

       Parameters should be syntactically the same for each inductive type.
       Type "expression" has no parameters
       but type "statically_in_bounds" has parameters
       "(max_val : N) (expr : Verilog.expresssion w)".

     and even if I try to eliminate the parameters like this:

       with statically_in_bounds : N -> expression 1 -> Prop :=
          | statically_in_bounds_size :
            (2 ^ w < max_val)%N -> statically_in_bounds max_val expr
          | statically_in_bounds_constant :
            (BV.to_N bv < max_val)%N -> statically_in_bounds max_val (IntegerLiteral w bv)

     I get:
       
       The reference expression was not found in the current environment.
   *)

  Inductive expression {env} : type -> Type :=
  | ArithmeticOp {w} (op : arithmeticop) : expression (Logic w) -> expression (Logic w) -> expression (Logic w)
  | LogicalOp {w}
    (op : logicalop)
    (lhs rhs : expression (Logic w))
    : expression (Logic 1)
  | BitwiseOp {w} (op : bitwiseop) : expression (Logic w) -> expression (Logic w) -> expression (Logic w)
  | ShiftOp {w1 w2}
    (op : shiftop)
    (lhs : expression (Logic w1))
    (rhs : expression (Logic w2))
    : expression (Logic w1)
  | UnaryOp {w} (op : unaryop) : expression (Logic w) -> expression (Logic (unaryop_result op w))
  | Conditional {w_val w_cond} : expression (Logic w_cond) -> expression (Logic w_val) -> expression (Logic w_val) -> expression (Logic w_val)
  | RangeSelect {w}
    (slice : Slice.t w)
    (wt : var_valid env (Slice.get_var slice))
    : expression (Logic w)
  | BitSelect {w_sel}
    (vec : Var.t)
    (sel : expression (Logic w_sel))
    (wt : var_valid env vec)
    : expression (Logic 1)
  (* We break up the concatenation to make the type more convenient *)
  | Concatenation {w1 w2} (e1 : expression (Logic w1)) (e2 : expression (Logic w2)) : expression (Logic (w1 + w2))
  | Replication {w} (count : positive) (e : expression (Logic w)) : expression (Logic (count * w))
  | IntegerLiteral (w : positive) : XBV.xbv (Npos w) -> expression (Logic w)
  | NamedExpression (var : Var.t) (wt : var_valid env var) : expression (Logic (Var.varType var))
  | Resize {w_from} (w_to : positive) (from : expression (Logic w_from)) : expression (Logic w_to)
  .

  Definition expr_type {env t} (e : expression t) := t.

  Inductive assign_target {env} : type -> Type :=
  | AssignVar
    (var : Var.t)
    (wt : var_valid env var)
    : assign_target (Logic (Var.varType var))
  | AssignBit
    (loc : Location.t)
    (wf : (Location.idx loc < Npos (Var.varType (Location.var loc)))%N)
    (wt : var_valid env (Location.var loc))
    : assign_target (Logic 1)
  | AssignSlice {w}
    (slice : Slice.t w)
    (wt : var_valid env (Slice.get_var slice))
    : assign_target (Logic w)
  | AssignConcat {w1 w2}
    (e1 : assign_target (Logic w1)) (e2 : assign_target (Logic w2))
    : assign_target (Logic (w1 + w2))
  .

  Fixpoint assign_target_writes {env w} (a : assign_target w) : LocationSet.t :=
    match a with
    | AssignVar v _ => LocationSet.of_variable v
    | AssignBit loc _ _  => LocationSet.singleton loc
    | AssignSlice slice _ => LocationSet.of_slice slice
    | AssignConcat t1 t2 => assign_target_writes t1 ∪ assign_target_writes t2
    end.

  Inductive assign_target_wf {env} : forall {t}, assign_target t -> Prop :=
  | AssignVar_wf {var wt}
    : assign_target_wf (AssignVar var wt)
  | AssignBit_wf {loc wf wt}
    : assign_target_wf (AssignBit loc wf wt)
  | AssignSlice_wf {w} {slice : Slice.t w} {wt}
    : assign_target_wf (AssignSlice slice wt)
  | AssignConcat_wf {w1 w2}
    {lhs : assign_target (Logic w1)} {rhs : assign_target (Logic w2)}
    (Hlhs_wf : assign_target_wf lhs)
    (Hrhs_wf : assign_target_wf rhs)
    (Hno_overlap : LocationSet.Disjoint (assign_target_writes lhs) (assign_target_writes rhs))
    : assign_target_wf (AssignConcat lhs rhs)
  .

  Unset Elimination Schemes.
  Inductive statement {env} :=
  | BlockingAssign {t} (lhs : assign_target t) (lhs_wf : assign_target_wf lhs) (rhs : expression t)
  | NonblockingAssign {t} (lhs : assign_target t) (lhs_wf : assign_target_wf lhs) (rhs : expression t)
  | If {w} (cond : expression (Logic w)) (ifT ifF : statement)
  | Block (body : list statement)
  .
  Set Elimination Schemes.

  Scheme statement_rec := Induction for statement Sort Set.
  Scheme statement_rect := Induction for statement Sort Type.
  Scheme statement_sind := Induction for statement Sort SProp.

  (* Rocq 9.1 finds the default induction principle by this name. *)
  Lemma statement_ind {env} (P : statement -> Prop)
    (Hassign : forall w (lhs : assign_target w) (lhs_wf : assign_target_wf lhs)
      (rhs : expression w), P (BlockingAssign lhs lhs_wf rhs))
    (Hnonblocking : forall w (lhs : assign_target w) (lhs_wf : assign_target_wf lhs)
      (rhs : expression w), P (NonblockingAssign lhs lhs_wf rhs))
    (Hif : forall w (cond : expression (Logic w)) ifT ifF,
      P ifT -> P ifF -> P (If cond ifT ifF))
    (Hblock : forall body, Forall P body -> P (Block body)) :
    forall s, P s.
  Proof.
    fix IH 1.
    intros [w lhs lhs_wf rhs | w lhs lhs_wf rhs | w cond ifT ifF | body].
    - apply Hassign.
    - apply Hnonblocking.
    - apply Hif; apply IH.
    - apply Hblock. induction body as [| stmt body IHbody]; constructor; auto.
  Qed.

  Inductive module_item {env} :=
  | Initial : statement -> module_item
  | AlwaysComb : statement -> module_item
  | AlwaysFF : statement -> module_item
  | ConcurrentAssertion : expression (Logic 1) -> module_item (* assert (@(posedge clk) expr)*)
  .

  Local Open Scope verilog.

  Lemma range_select_slice_wf {vec : Var.t} {hi lo : N} :
    (hi < Npos (Var.varType vec))%N ->
    (lo <= hi)%N ->
    (lo + (1 + hi - lo) <= Npos (Var.varType vec))%N.
  Proof. lia. Qed.

  Fixpoint expr_reads {env w} (e : Verilog.expression w) : LocationSet.t :=
    match e with
    | (Verilog.UnaryOp op operand) => expr_reads operand
    | (Verilog.ArithmeticOp op lhs rhs) => expr_reads lhs ∪ expr_reads rhs
    | (Verilog.LogicalOp op lhs rhs) => expr_reads lhs ∪ expr_reads rhs
    | (Verilog.BitwiseOp op lhs rhs) => expr_reads lhs ∪ expr_reads rhs
    | (Verilog.ShiftOp op lhs rhs) => expr_reads lhs ∪ expr_reads rhs
    | (Verilog.Conditional cond tBranch fBranch) => expr_reads cond ∪ expr_reads tBranch ∪ expr_reads fBranch
    | (Verilog.RangeSelect slice _) => LocationSet.of_slice slice
    | (Verilog.BitSelect vec (Verilog.IntegerLiteral _ xbv_idx) _) =>
      match XBV.to_N xbv_idx with
      | Some idx =>
        if (idx <? Npos (Var.varType vec))%N
        then LocationSet.singleton (Location.Mk vec idx)
        else LocationSet.empty
      | None => LocationSet.empty (* If index is X, result is always X *)
      end
    | (Verilog.BitSelect vec idx _) => LocationSet.of_variable vec ∪ expr_reads idx
    | (Verilog.Resize t expr) => expr_reads expr
    | (Verilog.Concatenation e1 e2) => expr_reads e1 ∪ expr_reads e2
    | (Verilog.Replication _ e) => expr_reads e
    | (Verilog.IntegerLiteral _ val) => { }
    | (Verilog.NamedExpression var _) => LocationSet.of_variable var
    end.

  Fixpoint expr_reads_vars {env w} (e : Verilog.expression w) : VarSet.t :=
    match e with
    | (Verilog.UnaryOp op operand) => expr_reads_vars operand
    | (Verilog.ArithmeticOp op lhs rhs) => VarSet.union (expr_reads_vars lhs) (expr_reads_vars rhs)
    | (Verilog.LogicalOp op lhs rhs) => VarSet.union (expr_reads_vars lhs) (expr_reads_vars rhs)
    | (Verilog.BitwiseOp op lhs rhs) => VarSet.union (expr_reads_vars lhs) (expr_reads_vars rhs)
    | (Verilog.ShiftOp op lhs rhs) => VarSet.union (expr_reads_vars lhs) (expr_reads_vars rhs)
    | (Verilog.Conditional cond tBranch fBranch) =>
      VarSet.union (expr_reads_vars cond) (VarSet.union (expr_reads_vars tBranch) (expr_reads_vars fBranch))
    | (Verilog.RangeSelect (Slice.Mk var _ _ _) _) => VarSet.singleton var
    | (Verilog.BitSelect vec idx _) => VarSet.add vec (expr_reads_vars idx)
    | (Verilog.Resize t expr) => expr_reads_vars expr
    | (Verilog.Concatenation e1 e2) => VarSet.union (expr_reads_vars e1) (expr_reads_vars e2)
    | (Verilog.Replication _ e) => expr_reads_vars e
    | (Verilog.IntegerLiteral _ val) => VarSet.empty
    | (Verilog.NamedExpression var _) => VarSet.singleton var
    end.

  Fixpoint statement_reads {env} (s : Verilog.statement) : LocationSet.t :=
    match s with
    | Verilog.BlockingAssign lhs _ rhs
    | Verilog.NonblockingAssign lhs _ rhs => expr_reads rhs (* ONLY looking at rhs here *)
    | Verilog.If cond ifT ifF => expr_reads cond ∪ statement_reads ifT ∪ statement_reads ifF
    | Verilog.Block body => LocationSet.union_all (map statement_reads body)
    end.

  Fixpoint statement_writes_blocking {env} (s : Verilog.statement) : LocationSet.t :=
    match s with
    | Verilog.BlockingAssign lhs _ rhs => assign_target_writes lhs (* ONLY looking at lhs here *)
    | Verilog.NonblockingAssign _ _ _ => {}
    | Verilog.If _ ifT ifF => statement_writes_blocking ifT ∪ statement_writes_blocking ifF
    | Verilog.Block body => LocationSet.union_all (map statement_writes_blocking body)
    end.

  Fixpoint statement_writes_nonblocking {env} (s : Verilog.statement) : LocationSet.t :=
    match s with
    | Verilog.NonblockingAssign lhs _ rhs => assign_target_writes lhs (* ONLY looking at lhs here *)
    | Verilog.BlockingAssign _ _ _ => {}
    | Verilog.If _ ifT ifF => statement_writes_nonblocking ifT ∪ statement_writes_nonblocking ifF
    | Verilog.Block body => LocationSet.union_all (map statement_writes_nonblocking body)
    end.

  Definition module_item_reads {env} (mi : Verilog.module_item) : LocationSet.t :=
    match mi with
    | Initial stmt => statement_reads stmt
    | AlwaysComb stmt => statement_reads stmt
    | AlwaysFF stmt => statement_reads stmt
    | ConcurrentAssertion expr => expr_reads expr
    end.

  Definition module_item_writes_blocking {env} (mi : Verilog.module_item) : LocationSet.t :=
    match mi with
    | Initial stmt => statement_writes_blocking stmt
    | AlwaysComb stmt => statement_writes_blocking stmt
    | AlwaysFF stmt => statement_writes_blocking stmt
    | ConcurrentAssertion expr => LocationSet.empty
    end.

  Definition module_item_writes_nonblocking {env} (mi : Verilog.module_item) : LocationSet.t :=
    match mi with
    | Initial stmt => statement_writes_nonblocking stmt
    | AlwaysComb stmt => statement_writes_nonblocking stmt
    | AlwaysFF stmt => statement_writes_nonblocking stmt
    | ConcurrentAssertion expr => LocationSet.empty
    end.

  Fixpoint module_body_reads {env} (mis : list Verilog.module_item) : LocationSet.t :=
    match mis with
    | [] => {}
    | hd :: tl => module_item_reads hd ∪ module_body_reads tl
    end.

  Lemma module_body_reads_app {env} b1 b2 :
    LocationSet.Equal
      (module_body_reads (b1 ++ b2))
      (module_body_reads b1 ∪ module_body_reads b2).
  Proof.
    revert b2.
    induction b1.
    all: intros; simpl.
    2: rewrite IHb1.
    all: LocationSet.setdec.
  Qed.

  Fixpoint module_body_writes_blocking {env} (mis : list Verilog.module_item) : LocationSet.t :=
    match mis with
    | [] => {}
    | hd :: tl => module_item_writes_blocking hd ∪ module_body_writes_blocking tl
    end.

  Lemma module_body_writes_blocking_app {env} b1 b2 :
    LocationSet.Equal
      (module_body_writes_blocking (b1 ++ b2))
      (module_body_writes_blocking b1 ∪ module_body_writes_blocking b2).
  Proof.
    revert b2.
    induction b1.
    all: intros; simpl.
    2: rewrite IHb1.
    all: LocationSet.setdec.
  Qed.

  Fixpoint module_body_writes_nonblocking {env} (mis : list Verilog.module_item) : LocationSet.t :=
    match mis with
    | [] => {}
    | hd :: tl => module_item_writes_nonblocking hd ∪ module_body_writes_nonblocking tl
    end.

  Lemma module_body_writes_nonblocking_app {env} b1 b2 :
    LocationSet.Equal
      (module_body_writes_nonblocking (b1 ++ b2))
      (module_body_writes_nonblocking b1 ∪ module_body_writes_nonblocking b2).
  Proof.
    revert b2.
    induction b1.
    all: intros; simpl.
    2: rewrite IHb1.
    all: LocationSet.setdec.
  Qed.

  Inductive module_items_sorted {env} : LocationSet.t -> list module_item -> Prop :=
    | module_items_sorted_nil vars : module_items_sorted vars []
    | module_items_sorted_cons vars mi mis :
      LocationSet.Subset (module_item_reads mi) vars ->
      LocationSet.Disjoint (module_item_writes_blocking mi) vars ->
      module_items_sorted (module_item_writes_blocking mi ∪ vars) mis ->
      module_items_sorted vars (mi :: mis)
  .

  (** Verilog modules *)
  Record vmodule {inputs outputs : list Var.t} :=
    MkMod
      { modName : name
      ; modEnv : environment
      ; modBody : list (@module_item modEnv)
      ; module_body_sorted : module_items_sorted (LocationSet.of_varset (VarSet.of_list inputs)) modBody
      ; modWfIODisjoint : disjoint inputs outputs
      ; modWfInputsNoDup : NoDup inputs
      ; modWfOutputsNoDup : NoDup outputs
      }
  .

  Arguments vmodule : clear implicits.

  Definition module_inputs {i o} (v : vmodule i o) : list Var.t := i.
  Definition module_outputs {i o} (v : vmodule i o) : list Var.t := o.

  Definition module_reads {i o} (v : vmodule i o) : LocationSet.t :=
    module_body_reads (modBody v).

  Definition module_writes_blocking {i o} (v : vmodule i o) : LocationSet.t :=
    module_body_writes_blocking (modBody v).

  Definition module_writes_nonblocking {i o} (v : vmodule i o) : LocationSet.t :=
    module_body_writes_nonblocking (modBody v).

  Definition module_locations {i o} (v : vmodule i o) : LocationSet.t :=
    LocationSet.of_varset (VarSet.of_list i)
    ∪ LocationSet.of_varset (VarSet.of_list o)
    ∪ module_reads v
    ∪ module_writes_blocking v
    ∪ module_writes_nonblocking v.

  Lemma module_input_output_disjoint {i o} (v : vmodule i o) :
    disjoint (module_inputs v) (module_outputs v).
  Proof. exact (modWfIODisjoint v). Qed.

  Definition var_names : list Var.t -> list name :=
    map Var.varName.

  Lemma empty_in_bounds : LocationSet.InBounds { }.
  Proof. intros loc Hin. exfalso. eapply LocationSet.empty_spec. eassumption. Qed.

  Lemma expr_reads_in_bounds {env w} (e : Verilog.expression w) :
    LocationSet.InBounds (expr_reads e).
  Proof.
    induction e; simpl.
    all: repeat apply LocationSet.union_in_bounds.
    all: auto using
      LocationSet.singleton_in_bounds, LocationSet.of_slice_in_bounds,
      LocationSet.of_variable_in_bounds, empty_in_bounds.
    destruct e; simpl.
    all: try apply LocationSet.union_in_bounds.
    all: auto using
      LocationSet.singleton_in_bounds, LocationSet.of_slice_in_bounds,
      LocationSet.of_variable_in_bounds, empty_in_bounds.
    simpl in *.
    autodestruct_eqn E.
    apply LocationSet.singleton_in_bounds.
    apply N.ltb_lt.
    assumption.
  Qed.

  Lemma statement_reads_in_bounds {env} s : LocationSet.InBounds (statement_reads s).
  Proof.
    induction s.
    - apply expr_reads_in_bounds.
    - apply expr_reads_in_bounds.
    - simpl. repeat apply LocationSet.union_in_bounds; auto using expr_reads_in_bounds.
    - apply LocationSet.union_all_in_bounds.
      apply Forall_map. assumption.
  Qed.

  Lemma assign_target_writes_in_bounds {env} w a : LocationSet.InBounds (assign_target_writes (w:=w) a).
  Proof.
    induction a.
    - apply LocationSet.of_variable_in_bounds.
    - apply LocationSet.singleton_in_bounds. exact wf.
    - apply LocationSet.of_slice_in_bounds.
    - simpl.
      apply LocationSet.union_in_bounds.
      all: assumption.
  Qed.
  
  Lemma statement_writes_blocking_in_bounds {env} s : LocationSet.InBounds (statement_writes_blocking s).
  Proof.
    induction s.
    - apply assign_target_writes_in_bounds.
    - apply empty_in_bounds.
    - simpl. apply LocationSet.union_in_bounds; assumption.
    - apply LocationSet.union_all_in_bounds.
      apply Forall_map. assumption.
  Qed.

  Lemma statement_writes_nonblocking_in_bounds {env} s : LocationSet.InBounds (statement_writes_nonblocking s).
  Proof.
    induction s.
    - apply empty_in_bounds.
    - apply assign_target_writes_in_bounds.
    - simpl. apply LocationSet.union_in_bounds; assumption.
    - apply LocationSet.union_all_in_bounds.
      apply Forall_map. assumption.
  Qed.

  Lemma module_item_reads_in_bounds {env} mi : LocationSet.InBounds (module_item_reads mi).
  Proof.
    destruct mi.
    - apply statement_reads_in_bounds.
    - apply statement_reads_in_bounds.
    - apply statement_reads_in_bounds.
    - apply expr_reads_in_bounds.
  Qed.

  Lemma module_item_writes_blocking_in_bounds {env} mi : LocationSet.InBounds (module_item_writes_blocking mi).
  Proof.
    destruct mi.
    - apply statement_writes_blocking_in_bounds.
    - apply statement_writes_blocking_in_bounds.
    - apply statement_writes_blocking_in_bounds.
    - apply empty_in_bounds.
  Qed.

  Lemma module_item_writes_nonblocking_in_bounds {env} mi : LocationSet.InBounds (module_item_writes_nonblocking mi).
  Proof.
    destruct mi.
    - apply statement_writes_nonblocking_in_bounds.
    - apply statement_writes_nonblocking_in_bounds.
    - apply statement_writes_nonblocking_in_bounds.
    - apply empty_in_bounds.
  Qed.

  Lemma module_body_reads_in_bounds {env} mis : LocationSet.InBounds (module_body_reads mis).
  Proof.
    induction mis; simpl.
    - apply empty_in_bounds.
    - apply LocationSet.union_in_bounds; auto using module_item_reads_in_bounds.
  Qed.

  Lemma module_body_writes_blocking_in_bounds {env} mis : LocationSet.InBounds (module_body_writes_blocking mis).
  Proof.
    induction mis; simpl.
    - apply empty_in_bounds.
    - apply LocationSet.union_in_bounds; auto using module_item_writes_blocking_in_bounds.
  Qed.

  Lemma module_body_writes_nonblocking_in_bounds {env} mis : LocationSet.InBounds (module_body_writes_nonblocking mis).
  Proof.
    induction mis; simpl.
    - apply empty_in_bounds.
    - apply LocationSet.union_in_bounds; auto using module_item_writes_nonblocking_in_bounds.
  Qed.

  Section show.
    Import Ascii.
    Import ShowNotation.
    Import String.
    Local Open Scope show_scope.
    Local Open Scope string.

    Fixpoint show_assign_target {env w} (t : assign_target w) : showM :=
      match t with
      | AssignVar var _ => show var
      | AssignBit loc _ _ => show loc
      | AssignSlice slice _ => show slice
      | AssignConcat t1 t2 => "{" << show_assign_target t1 << ", " << show_assign_target t2 << "}"
      end.

    Global Instance assign_target_Show {env w} : Show (assign_target w) :=
      { show := show_assign_target }.

    (* Note: this has to be a Fixpoint, since instance fields cannot be
       recursive *)
    Fixpoint show_expression {env w} (u : expression w) : showM :=
      match u with
      | ArithmeticOp op lhs rhs => "(" << show_expression lhs << " " << show op << " " << show_expression rhs << ")"
      | LogicalOp op lhs rhs => "(" << show_expression lhs << " " << show op << " " << show_expression rhs << ")"
      | BitwiseOp op lhs rhs => "(" << show_expression lhs << " " << show op << " " << show_expression rhs << ")"
      | ShiftOp op lhs rhs => "(" << show_expression lhs << " " << show op << " " << show_expression rhs << ")"
      | UnaryOp op e => "(" << show op << " " << show_expression e << ")"
      | Conditional cond ifT ifF => "(" << show_expression cond << " ? " << show_expression ifT << " : " << show_expression ifF << ")"
      | RangeSelect (Slice.Mk vec hi lo _) _ => show vec << "[" << show hi << ":" << show lo << "]"
      | BitSelect vec idx _ => show vec << "[" << show_expression idx << "]"
      | Concatenation lhs rhs => "{" << show_expression lhs << ", " << show_expression rhs << "}"
      | Replication count e => "{" << show count << "{" << show_expression e << "}}"
      | IntegerLiteral _ val => show val
      | NamedExpression var _ => show var
      | Resize to e => show to << "'(" << show_expression e << ")"
      end.

    Global Instance expression_Show {env w} : Show (expression w) :=
      { show := show_expression }.

    Global Instance statement_Show {env} : Show statement :=
      { show u :=
          match u with
          | Verilog.BlockingAssign lhs _ rhs =>
            show lhs << " = " << show rhs
          | Verilog.NonblockingAssign lhs _ rhs =>
            show lhs << " <= " << show rhs
          | Verilog.If cond ifT ifF =>
            "if (" << show cond << ") begin ... end else begin ... end"
          | Verilog.Block body =>
            "begin" << newline << "  ..." << newline << "end"
          end
      }.

    Global Instance module_item_Show {env} : Show module_item :=
      { show u :=
          match u with
          | Initial stmt => ("initial " << show stmt)%string
          | AlwaysComb stmt => ("always_comb " << show stmt)%string
          | AlwaysFF stmt => ("always_ff @(posedge clk) " << show stmt)%string
          | ConcurrentAssertion expr => ("assert property (@(posedge clk) " << show expr << ")")%string
          end
      }.
  End show.
End Verilog.

#[global] Hint Resolve
  Verilog.empty_in_bounds
  Verilog.expr_reads_in_bounds
  Verilog.statement_reads_in_bounds
  Verilog.statement_writes_blocking_in_bounds
  Verilog.statement_writes_nonblocking_in_bounds
  Verilog.module_item_reads_in_bounds
  Verilog.module_item_writes_blocking_in_bounds
  Verilog.module_item_writes_nonblocking_in_bounds
  Verilog.module_body_reads_in_bounds
  Verilog.module_body_writes_blocking_in_bounds
  Verilog.module_body_writes_nonblocking_in_bounds
  LocationSet.of_varset_in_bounds
  LocationSet.of_variable_in_bounds
  LocationSet.union_in_bounds
  : core.

Module Sort.
  Export Verilog (module_items_sorted(..)).
  Import Verilog.

  Implicit Types (env : environment).

  Lemma module_items_sorted_no_overwrite {env} inputs body :
    module_items_sorted inputs body ->
    LocationSet.Disjoint (module_body_writes_blocking body) inputs.
  Proof. induction 1; simpl; LocationSet.setdec. Qed.

  Lemma module_items_sorted_permute_vars {env} l l' body :
    LocationSet.Equal l l' ->
    module_items_sorted l body ->
    module_items_sorted l' body.
  Proof.
    intros Hpermute Hsorted.
    revert l' Hpermute.
    induction Hsorted; intros; constructor.
    - now rewrite <- Hpermute.
    - now rewrite <- Hpermute.
    - apply IHHsorted. LocationSet.setdec.
  Qed.

  Global Instance Proper_module_items_sorted_Equal {env} :
    Proper (LocationSet.Equal ==> eq ==> iff) module_items_sorted.
  Proof.
    intros vars vars' Hvars_eq body body' <-.
    split; intros H.
    - eapply module_items_sorted_permute_vars.
      + eassumption.
      + eassumption.
    - eapply module_items_sorted_permute_vars.
      + symmetry. eassumption.
      + eassumption.
  Qed.

  #[refine]
  Global Instance dec_module_items_sorted {env} vars ms : DecProp (module_items_sorted vars ms) :=
    traceBracket "Check sort" _.
  Proof.
    revert vars.
    induction ms as [|mi mis IH]; intros vars.
    - left. constructor.
    - destruct (dec (LocationSet.Subset (module_item_reads mi) vars)) as [Hreads|Hreads];
        [|right; inversion 1; contradiction].
      destruct (dec (LocationSet.Disjoint (module_item_writes_blocking mi) vars)) as [Hwrites|Hwrites];
        [|right; inversion 1; contradiction].
      destruct (IH (module_item_writes_blocking mi ∪ vars)) as [Hsorted|Hsorted].
      + left. constructor; assumption.
      + right. inversion 1. contradiction.
  Defined.

  Global Instance Proper_module_body_writes_blocking_Permutation_Equal {env} :
    Proper (@Permutation module_item ==> LocationSet.Equal) module_body_writes_blocking.
  Proof.
    intros mis1 mis2 Hmis.
    induction Hmis.
    all: simpl.
    all: LocationSet.setdec.
  Qed.

  Global Instance Proper_module_body_reads_Permutation_Equal {env} :
    Proper (@Permutation module_item ==> LocationSet.Equal) module_body_reads.
  Proof.
    intros mis1 mis2 Hmis.
    induction Hmis.
    all: simpl.
    all: LocationSet.setdec.
  Qed.

  Lemma module_body_writes_blocking_app {env} l1 l2 :
    LocationSet.Equal
      (module_body_writes_blocking (l1 ++ l2))
      (module_body_writes_blocking l1 ∪ module_body_writes_blocking l2).
  Proof.
    revert l2.
    induction l1; intros l2; simpl.
    - LocationSet.setdec.
    - rewrite IHl1. LocationSet.setdec.
  Qed.

  Lemma module_body_reads_app {env} l1 l2 :
    LocationSet.Equal
      (module_body_reads (l1 ++ l2))
      (module_body_reads l1 ∪ module_body_reads l2).
  Proof.
    revert l2.
    induction l1; intros l2; simpl.
    - LocationSet.setdec.
    - rewrite IHl1. LocationSet.setdec.
  Qed.

  Lemma module_items_sorted_skip {env} vars_skip vars_rest body :
    LocationSet.Disjoint vars_skip (module_body_reads body) ->
    module_items_sorted (vars_skip ∪ vars_rest) body ->
    module_items_sorted vars_rest body.
  Proof.
    revert vars_skip vars_rest.
    induction body; intros * Hnot_var_in Hsorted; [constructor|].
    inv Hsorted.
    simpl in *.
    constructor.
    - LocationSet.setdec.
    - LocationSet.setdec.
    - eapply IHbody with (vars_skip:=vars_skip).
      + LocationSet.setdec.
      + eapply Proper_module_items_sorted_Equal;
          [idtac|reflexivity|eassumption].
        LocationSet.setdec.
  Qed.

  Lemma module_items_sorted_add {env} extra inputs body :
    LocationSet.Disjoint extra (module_body_writes_blocking body) ->
    module_items_sorted inputs body ->
    module_items_sorted (extra ∪ inputs) body.
  Proof.
    intros Hnot_read Hsorted.
    revert extra Hnot_read.
    induction Hsorted; intros; constructor; simpl in Hnot_read.
    - LocationSet.setdec.
    - LocationSet.setdec.
    - setoid_replace
        (module_item_writes_blocking mi ∪ extra ∪ vars)
        with
        (extra ∪ module_item_writes_blocking mi ∪ vars)
        using relation LocationSet.Equal
        by LocationSet.setdec.
      apply IHHsorted.
      LocationSet.setdec.
  Qed.

  Lemma module_items_sorted_skip1 {env} var_skip vars_rest body :
    ~ LocationSet.In var_skip (module_body_reads body) ->
    module_items_sorted ({ var_skip }%verilog ∪ vars_rest) body ->
    module_items_sorted vars_rest body.
  Proof.
    intros * Hnot_in Hsorted.
    apply module_items_sorted_skip with (vars_skip:={var_skip}).
    - LocationSet.setdec.
    - apply Hsorted.
  Qed.

  Lemma module_items_sorted_app {env} inputs body1 body2 :
    module_items_sorted inputs body1 ->
    module_items_sorted (inputs ∪ module_body_writes_blocking body1) body2 ->
    module_items_sorted inputs (body1 ++ body2).
  Proof.
    intro Hsorted1.
    revert body2.
    induction Hsorted1; simpl; intros * Hsorted2.
    - setoid_replace (vars ∪ LocationSet.empty) with vars
        using relation LocationSet.Equal
        in Hsorted2
        by LocationSet.setdec.
      exact Hsorted2.
    - simpl. constructor.
      + assumption.
      + assumption.
      + apply IHHsorted1.
        setoid_replace
          ((module_item_writes_blocking mi ∪ vars) ∪ module_body_writes_blocking mis)
          with
          (vars ∪ module_item_writes_blocking mi ∪ module_body_writes_blocking mis)
          using relation LocationSet.Equal
          by LocationSet.setdec.
        exact Hsorted2.
  Qed.

  Lemma module_items_sorted_app_inv_head {env} inputs body1 body2 :
    module_items_sorted inputs (body1 ++ body2) ->
    module_items_sorted inputs body1.
  Proof.
    intros H.
    remember (body1 ++ body2) as body.
    revert body1 body2 Heqbody.
    induction H; intros.
    - symmetry in Heqbody. apply app_eq_nil in Heqbody.
      destruct Heqbody as [-> ->].
      constructor.
    - symmetry in Heqbody. apply app_eq_cons in Heqbody.
      destruct Heqbody as [[-> ->]|[body_middle [-> ->]]].
      + constructor.
      + constructor.
        * assumption.
        * assumption.
        * eapply IHmodule_items_sorted.
          reflexivity.
  Qed.

  Lemma module_items_sorted_app_inv_tail {env} inputs body1 body2 :
    module_items_sorted inputs (body1 ++ body2) ->
    module_items_sorted (inputs ∪ module_body_writes_blocking body1) body2.
  Proof.
    intros H.
    remember (body1 ++ body2) as body.
    revert body1 body2 Heqbody.
    induction H; intros.
    - symmetry in Heqbody. apply app_eq_nil in Heqbody.
      destruct Heqbody as [-> ->].
      constructor.
    - symmetry in Heqbody. apply app_eq_cons in Heqbody.
      destruct Heqbody as [[-> ->]|[body_middle [-> ->]]].
      + simpl.
        setoid_replace (vars ∪ { }) with vars
          using relation LocationSet.Equal by LocationSet.setdec.
        constructor.
        all: assumption.
      + simpl.
        setoid_replace
          (vars ∪ module_item_writes_blocking mi ∪ module_body_writes_blocking body_middle)
          with
          ((module_item_writes_blocking mi ∪ vars) ∪ module_body_writes_blocking body_middle)
          using relation LocationSet.Equal
          by LocationSet.setdec.
        apply IHmodule_items_sorted.
        reflexivity.
  Qed.

  Equations sort_module_items_split_ready {env}
    (ready : LocationSet.t)
    (chosen : list module_item)
    (skipped : list module_item)
    (mis : list module_item)
    : option (LocationSet.t * list module_item * list module_item) := {
    | ready, chosen, skipped, [] => Some (ready, chosen, skipped)
    | ready, chosen, skipped, (mi :: mis')
      with LocationSet.disjoint (module_item_writes_blocking mi) ready,
           LocationSet.subset (module_item_reads mi) ready => {
      | false, _    =>
        (* trace ("Conflict on " ++ to_string mi) *) None (* Conflict *)
      | true, false => (* Not ready *)
        sort_module_items_split_ready ready chosen (mi :: skipped) mis'
      | true, true => (* Ready *)
        sort_module_items_split_ready (module_item_writes_blocking mi ∪ ready) (mi :: chosen) skipped mis'
    }
  }.

  (* Having fuel for this is disgusting, yes, but we are
     non-structurally recursing on ms.  We know that
     sort_module_items_select_tailrec returns a smaller list than it
     is given, but proving that at the point of the recursive call
     means either adding a railroad pattern to see the equality and
     use sort_module_items_select_tailrec_perm, OR making
     sort_module_items_select_tailrec return a proof that the list it
     returns is smaller than its argument, which is too much of a
     change to that function.
   *)
  Equations sort_module_items_tailrec {env}
    (fuel : nat)
    (vars_ready : LocationSet.t)
    (ms : list module_item)
    (sorted : list module_item)
    : option (list module_item) by struct fuel := {
      | _, vars_ready, [], sorted => Some (rev sorted)
      | 0, vars_ready, _, sorted => (* trace "Ran out of fuel" *) None
      | (S fuel'), vars_ready, ms, sorted with ((* trace ("Ready: " ++ to_string vars_ready) *) sort_module_items_split_ready vars_ready [] [] ms) => {
        | None => (* trace "Chosing failed" *) None
        | Some (vars_ready', [], rest) =>
          (* trace ("Chosing picked nothing in " ++ to_string rest) *) None
        | Some (vars_ready', chosen, rest) =>
          (* trace ("Chose " ++ to_string chosen) *) (sort_module_items_tailrec fuel' vars_ready' rest (chosen ++ sorted))
      }
    }.

  Definition sort_module_items {env} ready body : option (list module_item) :=
     sort_module_items_tailrec (length body) ready body [].

  Lemma sort_module_items_split_ready_perm {env} ready chosen skipped mis ready' chosen' skipped' :
    sort_module_items_split_ready ready chosen skipped mis = Some (ready', chosen', skipped') ->
    Permutation (chosen ++ skipped ++ mis) (chosen' ++ skipped').
  Proof.
    funelim (sort_module_items_split_ready ready chosen skipped mis); intros Hsplit.
    - (* Done *)
      inv Hsplit.
      rewrite app_nil_r.
      (* rewrite <- ! Permutation_rev. *)
      reflexivity.
    - (* Skip *)
      apply H in Hsplit. cbn in Hsplit.
      rewrite <- Hsplit.
      rewrite Permutation_middle.
      rewrite Permutation_middle.
      reflexivity.
    - (* Ready *)
      apply H in Hsplit. cbn in Hsplit.
      rewrite <- Hsplit.
      rewrite Permutation_middle.
      reflexivity.
    - inv Hsplit.
  Qed.

  Lemma sort_module_items_split_ready_sorted {env} initial_inputs ready chosen skipped mis ready' chosen' rest' :
    module_items_sorted initial_inputs (rev chosen) ->
    LocationSet.Equal (initial_inputs ∪ module_body_writes_blocking chosen) ready ->
    sort_module_items_split_ready ready chosen skipped mis = Some (ready', chosen', rest') ->
    module_items_sorted initial_inputs (rev chosen').
  Proof.
    funelim (sort_module_items_split_ready ready chosen skipped mis);
      intros Hsorted Hready Hsplit.
    - inv Hsplit. exact Hsorted.
    - rewrite LocationSet.subset_spec in Heq.
      rewrite LocationSet.disjoint_spec in Heq0.
      eapply H.
      + simpl. apply module_items_sorted_app.
        * assumption.
        * rewrite <- Permutation_rev.
          constructor.
          -- LocationSet.setdec.
          -- LocationSet.setdec.
          -- constructor.
      + simpl. LocationSet.setdec.
      + exact Hsplit.
    - eapply H; eassumption.
    - inv Hsplit.
  Qed.

  Lemma sort_module_items_split_ready_stable {env} initial_inputs ready chosen skipped mis :
    module_items_sorted initial_inputs (rev chosen ++ mis) ->
    LocationSet.Equal ready (initial_inputs ∪ Verilog.module_body_writes_blocking chosen) ->
    exists ready',
      LocationSet.Equal ready' (ready ∪ Verilog.module_body_writes_blocking mis) /\
      sort_module_items_split_ready ready chosen skipped mis = Some (ready', rev mis ++ chosen, skipped).
  Proof.
    funelim (sort_module_items_split_ready ready chosen skipped mis);
      intros Hsorted Hready_correct.
    - exists ready. split.
      + simpl. LocationSet.setdec.
      + reflexivity.
    - rewrite LocationSet.subset_spec in Heq.
      rewrite LocationSet.disjoint_spec in Heq0.
      simpl in H. rewrite <- app_assoc in H. simpl in H.
      apply H in Hsorted; [|LocationSet.setdec].
      destruct Hsorted as [ready' [Hready' Htail]].
      (* rewrite Hready' in *. clear ready'. *)
      rewrite Htail.
      simpl.
      rewrite <- app_assoc. exists ready'. split.
      + LocationSet.setdec.
      + reflexivity.
    - (* Skip. Impossible *)
      exfalso.
      apply module_items_sorted_app_inv_tail in Hsorted. inv Hsorted.
      rewrite <- Permutation_rev in *.
      rewrite <- Hready_correct in H2.
      apply LocationSet.subset_spec in H2.
      congruence.
    - (* Write conflict. Impossible *)
      exfalso.
      apply module_items_sorted_app_inv_tail in Hsorted. inv Hsorted.
      rewrite <- Permutation_rev in *.
      rewrite <- Hready_correct in H3.
      apply LocationSet.disjoint_spec in H3.
      congruence.
  Qed.

  Lemma sort_module_items_split_ready_writes {env} initial_inputs ready chosen skipped mis ready' chosen' skipped' :
    LocationSet.Equal ready (initial_inputs ∪ module_body_writes_blocking chosen) ->
    sort_module_items_split_ready ready chosen skipped mis = Some (ready', chosen', skipped') ->
    LocationSet.Equal ready' (initial_inputs ∪ module_body_writes_blocking chosen').
  Proof.
    funelim (sort_module_items_split_ready ready chosen skipped mis); intros Hwrites_ready Hsplit.
    - inv Hsplit. LocationSet.setdec.
    - rewrite LocationSet.subset_spec in Heq.
      rewrite LocationSet.disjoint_spec in Heq0.
      eapply H in Hsplit.
      + exact Hsplit.
      + simpl. LocationSet.setdec.
    - eapply H; eassumption.
    - inv Hsplit.
  Qed.

  Theorem sort_module_items_tailrec_permutation {env} fuel body sorted body' vars_ready :
    sort_module_items_tailrec fuel vars_ready body sorted = Some body' ->
    Permutation (sorted ++ body) body'.
  Proof.
    funelim (sort_module_items_tailrec fuel vars_ready body sorted); simpl.
    - (* Done *)
      intros H. inv H.
      rewrite List.app_nil_r.
      apply Permutation_rev.
    - (* Out of fuel *)
      inversion 1.
    - (* Selected nothing *)
      inversion 1.
    - intros Hrest.
      apply H in Hrest. (* ; [|constructor]. *)
      apply sort_module_items_split_ready_perm in Heq.
      rewrite <- Hrest.
      rewrite Heq.
      rewrite app_assoc.
      apply Permutation_app_tail.
      apply Permutation_app_comm.
    - (* Select failed *)
      inversion 1.
  Qed.

  Theorem sort_module_items_tailrec_sorted {env} fuel initial_inputs ready body sorted_acc sorted:
    module_items_sorted initial_inputs (rev sorted_acc) ->
    LocationSet.Equal (initial_inputs ∪ module_body_writes_blocking sorted_acc) ready ->
    sort_module_items_tailrec fuel ready body sorted_acc = Some sorted ->
    module_items_sorted initial_inputs sorted.
  Proof.
    funelim (sort_module_items_tailrec fuel ready body sorted_acc).
    all: simpl.
    all: intros Hsorted Hsub Hsort.
    - inv Hsort. exact Hsorted.
    - inv Hsort.
    - inv Hsort.
    - apply H.
      (* + constructor. *)
      + rewrite rev_app_distr.
        apply module_items_sorted_app.
        * exact Hsorted.
        * eapply sort_module_items_split_ready_sorted in Heq.
          -- exact Heq.
          -- constructor.
          -- rewrite <- Permutation_rev. LocationSet.setdec.
      + rewrite module_body_writes_blocking_app.
        apply sort_module_items_split_ready_writes
          with (initial_inputs:= initial_inputs ∪ module_body_writes_blocking sorted)
          in Heq.
        * LocationSet.setdec.
        * simpl. LocationSet.setdec.
      + exact Hsort.
    - inv Hsort.
  Qed.

  Lemma sort_module_items_tailrec_stable {env} fuel initial_inputs ready sorted mis :
    module_items_sorted initial_inputs (rev sorted ++ mis) ->
    LocationSet.Equal ready (initial_inputs ∪ Verilog.module_body_writes_blocking sorted) ->
    fuel >= length mis ->
    sort_module_items_tailrec fuel ready mis sorted = Some (rev sorted ++ mis).
  Proof.
    funelim (sort_module_items_tailrec fuel ready mis sorted).
    all: intros Hsorted Hready Hfuel.
    - rewrite app_nil_r. reflexivity.
    - simpl in Hfuel. lia.
    - destruct sort_module_items_split_ready_stable
        with
          (initial_inputs:=vars_ready)
          (ready:=vars_ready)
          (chosen:=@nil module_item)
          (skipped:=@nil module_item)
          (mis:=m::l)
        as [sorted' [Hready' Hsorted']].
      + simpl. apply module_items_sorted_app_inv_tail in Hsorted.
        rewrite <- Permutation_rev in Hsorted.
        rewrite Hready.
        exact Hsorted.
      + simpl. LocationSet.setdec.
      + rewrite Hsorted' in Heq. inv Heq.
        rewrite app_nil_r in H1.
        apply app_eq_nil in H1.
        intuition discriminate.
    - destruct sort_module_items_split_ready_stable
        with
          (initial_inputs:=vars_ready)
          (ready:=vars_ready)
          (chosen:=@nil module_item)
          (skipped:=@nil module_item)
          (mis:=m::l)
        as [sorted' [Hready' Hsorted']].
      + simpl. apply module_items_sorted_app_inv_tail in Hsorted.
        rewrite <- Permutation_rev in Hsorted.
        rewrite Hready.
        exact Hsorted.
      + simpl. LocationSet.setdec.
      + rewrite Hsorted' in Heq; inv Heq.
        rewrite ! app_nil_r in *.
        rewrite H2.
        erewrite H.
        all: try rewrite <- H2.
        all: try rewrite ! rev_app_distr.
        all: try rewrite rev_involutive.
        * reflexivity.
        * exact Hsorted.
        * simpl in Hready'.
          rewrite ! module_body_writes_blocking_app.
          rewrite <- Permutation_rev.
          simpl.
          LocationSet.setdec.
        * simpl. lia.
    - destruct sort_module_items_split_ready_stable
        with
          (initial_inputs:=vars_ready)
          (ready:=vars_ready)
          (chosen:=@nil module_item)
          (skipped:=@nil module_item)
          (mis:=m::l)
        as [sorted' [Hready' Hsorted']].
      + simpl. apply module_items_sorted_app_inv_tail in Hsorted.
        rewrite <- Permutation_rev in Hsorted.
        rewrite Hready.
        exact Hsorted.
      + simpl. LocationSet.setdec.
      + rewrite Hsorted' in Heq. inv Heq.
  Qed.

  (******************************************
   *
   * Topological sort specification
   *
   ******************************************)

  Theorem sort_module_items_permutation {env} body body' vars_ready :
    sort_module_items vars_ready body = Some body' ->
    Permutation body body'.
  Proof.
    unfold sort_module_items. intros H.
    apply sort_module_items_tailrec_permutation in H.
    apply H.
  Qed.

  Theorem sort_module_items_sorted {env} inputs body body':
    sort_module_items inputs body = Some body' ->
    module_items_sorted inputs body'.
  Proof.
    unfold sort_module_items.
    intros Hsort.
    eapply sort_module_items_tailrec_sorted in Hsort.
    - exact Hsort.
    - apply module_items_sorted_nil.
    - LocationSet.setdec.
  Qed.

  Theorem sort_module_items_stable {env} inputs body :
    module_items_sorted inputs body ->
    sort_module_items inputs body = Some body.
  Proof.
    unfold sort_module_items.
    intros Hsorted.
    erewrite sort_module_items_tailrec_stable.
    - reflexivity.
    - exact Hsorted.
    - simpl. LocationSet.setdec.
    - lia.
  Qed.

  Section map.
    Context {env}.
    Context
      (f : module_item -> module_item)
      (f_preserve_reads : forall mi, LocationSet.Equal (module_item_reads (f mi)) (module_item_reads mi))
      (f_preserve_writes : forall mi, LocationSet.Equal (module_item_writes_blocking (f mi)) (module_item_writes_blocking mi)).

    Lemma sort_module_items_split_ready_map_some ready1 ready1' ready2 chosen skipped mis chosen' skipped' :
      LocationSet.Equal ready1 ready2 ->
      sort_module_items_split_ready ready1 chosen skipped mis
        = Some (ready1', chosen', skipped') ->
      exists ready2',
        LocationSet.Equal ready1' ready2' /\
        sort_module_items_split_ready ready2 (map f chosen) (map f skipped) (map f mis)
          = Some (ready2', map f chosen', map f skipped').
     Proof.
       funelim (sort_module_items_split_ready ready1 chosen skipped mis).
       all: intros Hready Hsort.
       all: simpl; simp sort_module_items_split_ready in *.
       - inv Hsort. exists ready2. split.
         + assumption.
         + reflexivity.
       - setoid_rewrite f_preserve_reads. rewrite Hready in Heq. rewrite Heq.
         setoid_rewrite f_preserve_writes. rewrite Hready in Heq0. rewrite Heq0.
         eapply H.
         + rewrite f_preserve_writes, Hready. reflexivity.
         + exact Hsort.
       - setoid_rewrite f_preserve_reads. rewrite Hready in Heq. rewrite Heq.
         setoid_rewrite f_preserve_writes. rewrite Hready in Heq0. rewrite Heq0.
         apply H. all: assumption.
       - inv Hsort.
     Qed.

    Lemma sort_module_items_split_ready_map_none ready1 ready2 chosen skipped mis :
      LocationSet.Equal ready1 ready2 ->
      sort_module_items_split_ready ready1 chosen skipped mis = None ->
      sort_module_items_split_ready ready2 (map f chosen) (map f skipped) (map f mis) = None.
     Proof.
       funelim (sort_module_items_split_ready ready1 chosen skipped mis).
       all: intros Hready Hsort.
       all: simpl; simp sort_module_items_split_ready in *.
       - inv Hsort.
       - setoid_rewrite f_preserve_reads. rewrite Hready in Heq. rewrite Heq.
         setoid_rewrite f_preserve_writes. rewrite Hready in Heq0. rewrite Heq0.
         eapply H.
         + rewrite f_preserve_writes, Hready. reflexivity.
         + exact Hsort.
       - setoid_rewrite f_preserve_reads. rewrite Hready in Heq. rewrite Heq.
         setoid_rewrite f_preserve_writes. rewrite Hready in Heq0. rewrite Heq0.
         apply H. all: assumption.
       - setoid_rewrite f_preserve_writes. rewrite Hready in Heq. rewrite Heq.
         reflexivity.
     Qed.

    Lemma sort_module_items_tailrec_map_some fuel inputs1 inputs2 mis sorted sorted' :
      LocationSet.Equal inputs1 inputs2 ->
      sort_module_items_tailrec fuel inputs1 mis sorted = Some sorted' ->
      sort_module_items_tailrec fuel inputs2 (map f mis) (map f sorted) = Some (map f sorted').
    Proof.
      funelim (sort_module_items_tailrec fuel inputs1 mis sorted).
      all: intros Hinputs_eq Hsort.
      all: simpl; simp sort_module_items_tailrec; simpl.
      - inv Hsort. rewrite map_rev. reflexivity.
      - inv Hsort.
      - inv Hsort.
      - eapply sort_module_items_split_ready_map_some in Heq; [|exact Hinputs_eq].
        destruct Heq as [ready2' [Hready2' Hsplit]].
        simpl in Hsplit. rewrite Hsplit. simpl.
        replace (f m0 :: map f l1 ++ map f sorted) with (map f (m0 :: l1 ++ sorted))
          by now rewrite <- map_app.
        apply H.
        * assumption.
        * assumption.
      - inv Hsort.
    Qed.

    Lemma sort_module_items_tailrec_map_none fuel inputs1 inputs2 mis sorted :
      LocationSet.Equal inputs1 inputs2 ->
      sort_module_items_tailrec fuel inputs1 mis sorted = None ->
      sort_module_items_tailrec fuel inputs2 (map f mis) (map f sorted) = None.
    Proof.
      funelim (sort_module_items_tailrec fuel inputs1 mis sorted).
      all: intros Hinputs_eq Hsort.
      all: simpl; simp sort_module_items_tailrec; simpl.
      - inv Hsort.
      - eapply sort_module_items_split_ready_map_some in Heq; [|exact Hinputs_eq].
        destruct Heq as [ready2' [Hready2' Hsplit]].
        simpl in Hsplit. rewrite Hsplit.
        reflexivity.
      - eapply sort_module_items_split_ready_map_some in Heq; [|exact Hinputs_eq].
        destruct Heq as [ready2' [Hready2' Hsplit]].
        simpl in Hsplit. rewrite Hsplit. simpl.
        replace (f m0 :: map f l1 ++ map f sorted) with (map f (m0 :: l1 ++ sorted))
          by now rewrite <- map_app.
        apply H.
        + assumption.
        + assumption.
      - eapply sort_module_items_split_ready_map_none in Heq; [|exact Hinputs_eq].
        simpl in Heq. rewrite Heq.
        reflexivity.
    Qed.

    Lemma sort_module_items_map inputs mis :
      sort_module_items inputs (map f mis)
        = option_map (map f) (sort_module_items inputs mis).
    Proof.
      unfold sort_module_items.
      rewrite length_map.
      destruct (sort_module_items_tailrec (Datatypes.length mis) inputs mis []) eqn:Hsort; simpl.
      - eapply sort_module_items_tailrec_map_some in Hsort; [|reflexivity]. simpl in Hsort.
        exact Hsort.
      - eapply sort_module_items_tailrec_map_none in Hsort; [|reflexivity]. simpl in Hsort.
        exact Hsort.
    Qed.
  End map.

  Definition vmodule_sortable {i o} (v : vmodule i o) : Prop :=
    exists sorted, sort_module_items (LocationSet.of_varset (VarSet.of_list i)) (Verilog.modBody v) = Some sorted.

  Lemma sortable_decidable {i o} (v : vmodule i o) : {vmodule_sortable v} + {~ vmodule_sortable v}.
  Proof. left. exists (modBody v). apply sort_module_items_stable, module_body_sorted. Qed.

  (* Checking that typeclasses eauto can indeed find this instance *)
  Goal (forall i o (v : vmodule i o), DecProp (vmodule_sortable v)). typeclasses eauto. Qed.

  Definition vmodule_sorted {i o} (v : vmodule i o) :=
    module_items_sorted (LocationSet.of_varset (VarSet.of_list i)) (modBody v).
End Sort.

Module RawVerilog.
  Include VerilogCommon.

  Inductive expression : Type :=
  | ArithmeticOp (op : arithmeticop) (lhs rhs : expression)
  | LogicalOp (op : logicalop) (lhs rhs : expression)
  | BitwiseOp (op : bitwiseop) (lhs rhs : expression)
  | ShiftOp (op : shiftop) (lhs rhs : expression)
  | UnaryOp (op : unaryop) (expr : expression)
  | Conditional (cond ifT ifF : expression)
  | RangeSelect (vec hi lo : expression)
  | BitSelect (vec idx : expression)
  (* We break up the concatenation to make the type more convenient *)
  | Concatenation (lhs rhs : expression)
  | Replication (count : N) (expr : expression)
  | IntegerLiteral (val : RawXBV.xbv)
  | NamedExpression (var : Var.t)
  | Resize (to : N) (expr : expression)
  .

  Inductive statement :=
  | BlockingAssign (lhs rhs : expression)
  | NonblockingAssign (lhs rhs : expression)
  | If (cond : expression) (ifT ifF : statement)
  | Block (body : list statement)
  .

  Inductive module_item :=
  | Initial : statement -> module_item
  | AlwaysComb : statement -> module_item
  | AlwaysFF : statement -> module_item
  | ConcurrentAssertion : expression -> module_item (* assert (@(posedge clk) expr)*)
  .

  (** Verilog modules *)
  Record vmodule :=
    MkMod
      { modName : name
      ; modVariableDecls : list variable_declaration
      ; modBody : list module_item
      }
  .
End RawVerilog.

Module Typecheck.

Implicit Types (env : Verilog.environment).

Definition tc_var {env} (var : Var.t) : result (Verilog.var_valid env var) :=
  assert_dec _ ("Undeclared variable or type mismatch: " ++ Var.varName var)%string.

Equations cast_width {env t1} (err : string) (t2 : Verilog.type) (e : Verilog.expression t1)
  : result (Verilog.expression t2) :=
@cast_width _ (Verilog.Logic w1) err (Verilog.Logic w2) e with (Pos.eq_dec w1 w2) := {
  | left E => inr (rew (f_equal Verilog.Logic E) in e)
  | right _ => inl (err
    ++ " (Tried to use expression of width "
    ++ to_string (Pos.to_nat w1) ++ " as width " ++ to_string (Pos.to_nat w2) ++ ")")%string
}.

Equations positive_width (err : string) (w : N) : result positive := {
| err, 0%N => inl err
| err, Npos w => inr w
}.

Equations tc_literal {env} {w : N} (bits : XBV.xbv w) : result { t & Verilog.expression t } :=
  @tc_literal _ 0%N bits := inl "0 width not allowed in literal"%string;
  @tc_literal _ (Npos w) bits := inr (_; Verilog.IntegerLiteral w bits).

Equations tc_expr {env} (expr : RawVerilog.expression) : result { w & Verilog.expression w } := {
| RawVerilog.ArithmeticOp op lhs rhs =>
  let* (Verilog.Logic w_lhs; t_lhs) := tc_expr lhs in
  let* (Verilog.Logic w_rhs; t_rhs) := tc_expr rhs in
  let* t_rhs' := cast_width ("Different widths in " ++ to_string op) (Verilog.Logic w_lhs) t_rhs in
  inr (_; Verilog.ArithmeticOp op t_lhs t_rhs')
| RawVerilog.LogicalOp op lhs rhs =>
  let* (Verilog.Logic w_lhs; t_lhs) := tc_expr lhs in
  let* (Verilog.Logic w_rhs; t_rhs) := tc_expr rhs in
  let* t_rhs' := cast_width ("Different widths in " ++ to_string op) (Verilog.Logic w_lhs) t_rhs in
  inr (_; Verilog.LogicalOp op t_lhs t_rhs')
| RawVerilog.BitwiseOp op lhs rhs =>
  let* (Verilog.Logic w_lhs; t_lhs) := tc_expr lhs in
  let* (Verilog.Logic w_rhs; t_rhs) := tc_expr rhs in
  let* t_rhs' := cast_width ("Different widths in " ++ to_string op) (Verilog.Logic w_lhs) t_rhs in
  inr (_; Verilog.BitwiseOp op t_lhs t_rhs')
| RawVerilog.ShiftOp op lhs rhs =>
  let* (Verilog.Logic w_lhs; t_lhs) := tc_expr lhs in
  let* (Verilog.Logic w_rhs; t_rhs) := tc_expr rhs in
  inr (_; Verilog.ShiftOp op t_lhs t_rhs)
| RawVerilog.UnaryOp op expr =>
  let* (Verilog.Logic w_expr; t_expr) := tc_expr expr in
  inr (_; Verilog.UnaryOp op t_expr)
| RawVerilog.Conditional cond ifTrue ifFalse =>
  let* (Verilog.Logic w_cond; t_cond) := tc_expr cond in
  let* (Verilog.Logic w_ifTrue; t_ifTrue) := tc_expr ifTrue in
  let* (Verilog.Logic w_ifFalse; t_ifFalse) := tc_expr ifFalse in
  let* t_ifFalse' := cast_width "Different widths in conditional" (Verilog.Logic w_ifTrue) t_ifFalse in
  inr (_; Verilog.Conditional t_cond t_ifTrue t_ifFalse')
| RawVerilog.RangeSelect (RawVerilog.NamedExpression vec) (RawVerilog.IntegerLiteral hi_lit) (RawVerilog.IntegerLiteral lo_lit) =>
  let* wt := tc_var vec in
  let* hi := opt_to_sum "Xs in range bound"%string (RawXBV.to_N hi_lit) in
  let* lo := opt_to_sum "Xs in range bound"%string (RawXBV.to_N lo_lit) in
  let* wf := assert_dec _ "Range select out-of-bounds"%string in
  inr (_; Verilog.RangeSelect (Slice.Mk vec hi lo wf) wt) ;
| RawVerilog.RangeSelect vec _ _ =>
  raise "Range select must have variable target, literal bounds"%string ;
| RawVerilog.BitSelect (RawVerilog.NamedExpression vec) idx =>
  let* wt := tc_var vec in
  let* (Verilog.Logic w_idx; t_idx) := tc_expr idx in
  inr (_; Verilog.BitSelect vec t_idx wt)
| RawVerilog.BitSelect _ _ =>
  raise "BitSelect must target variable"%string
| RawVerilog.Concatenation lhs rhs =>
  let* (Verilog.Logic w_lhs; t_lhs) := tc_expr lhs in
  let* (Verilog.Logic w_rhs; t_rhs) := tc_expr rhs in
  inr (_; Verilog.Concatenation t_lhs t_rhs)
| RawVerilog.Replication count expr =>
  let* count := positive_width "0 replication count not allowed"%string count in
  let* (Verilog.Logic w_expr; t_expr) := tc_expr expr in
  inr (_; Verilog.Replication count t_expr)
| RawVerilog.IntegerLiteral bits =>
  tc_literal (XBV.of_bits bits)
| RawVerilog.NamedExpression var =>
  let* wt := tc_var var in
  inr (_; Verilog.NamedExpression var wt)
| RawVerilog.Resize to expr =>
  let* (Verilog.Logic w_expr; t_expr) := tc_expr expr in
  let* to := positive_width "Cannot resize to 0"%string to in
  inr (_; Verilog.Resize to t_expr)
}.

Equations tc_assign_target {env} : RawVerilog.expression -> result { w & Verilog.assign_target w } := {
| RawVerilog.NamedExpression var =>
  let* wt := tc_var var in
  inr (_; Verilog.AssignVar var wt)
| RawVerilog.BitSelect (RawVerilog.NamedExpression var) (RawVerilog.IntegerLiteral idx_bits) =>
  let* wt := tc_var var in
  let* idx := opt_to_sum "Xs in bit-select"%string (RawXBV.to_N idx_bits) in
  let* wf := assert_dec _ "Bit-select index (lhs) out of bounds"%string in
  inr (_; Verilog.AssignBit (Location.Mk var idx) wf wt)
| RawVerilog.RangeSelect (RawVerilog.NamedExpression var) (RawVerilog.IntegerLiteral hi_bits) (RawVerilog.IntegerLiteral lo_bits) =>
  let* wt := tc_var var in
  let* hi := opt_to_sum "Xs in range-select hi"%string (RawXBV.to_N hi_bits) in
  let* lo := opt_to_sum "Xs in range-select lo"%string (RawXBV.to_N lo_bits) in
  let* wf := assert_dec _ "Range select out-of-bounds"%string in
  inr (_; Verilog.AssignSlice (Slice.Mk var hi lo wf) wt)
| RawVerilog.Concatenation lhs rhs =>
  let* (Verilog.Logic w_lhs; t_lhs) := tc_assign_target lhs in
  let* (Verilog.Logic w_rhs; t_rhs) := tc_assign_target rhs in
  inr (_; Verilog.AssignConcat t_lhs t_rhs)
| _ => inl "Invalid assignment LHS"%string
}.

Equations check_assign_target_wf {env w} (t : Verilog.assign_target w) : result (Verilog.assign_target_wf t) := {
| Verilog.AssignVar var wt => inr Verilog.AssignVar_wf
| Verilog.AssignBit loc wf wt => inr Verilog.AssignBit_wf
| Verilog.AssignSlice slice wt => inr Verilog.AssignSlice_wf
| Verilog.AssignConcat lhs rhs =>
  let* lhs_wf := check_assign_target_wf lhs in
  let* rhs_wf := check_assign_target_wf rhs in
  let* writes_disjoint := assert_dec
    (LocationSet.Disjoint (Verilog.assign_target_writes lhs) (Verilog.assign_target_writes rhs))
    "Overlapping writes in single assign target"%string in
  inr (Verilog.AssignConcat_wf lhs_wf rhs_wf writes_disjoint)
}.

Equations tc_statement {env} : RawVerilog.statement -> result Verilog.statement := {
| RawVerilog.NonblockingAssign lhs rhs =>
  let* (w_lhs; t_lhs) := tc_assign_target lhs in
  let* (w_rhs; t_rhs) := tc_expr rhs in
  let* t_rhs' := cast_width "Different widths in nonblocking assign" w_lhs t_rhs in
  let* lhs_wf := check_assign_target_wf t_lhs in
  inr (Verilog.NonblockingAssign t_lhs _ t_rhs')
| RawVerilog.BlockingAssign lhs rhs =>
  let* (w_lhs; t_lhs) := tc_assign_target lhs in
  let* (w_rhs; t_rhs) := tc_expr rhs in
  let* t_rhs' := cast_width "Different widths in blocking assign" w_lhs t_rhs in
  let* lhs_wf := check_assign_target_wf t_lhs in
  inr (Verilog.BlockingAssign t_lhs _ t_rhs')
| RawVerilog.If cond ifT ifF =>
  let* (Verilog.Logic w_cond; t_cond) := tc_expr cond in
  let* t_ifT := tc_statement ifT in
  let* t_ifF := tc_statement ifF in
  inr (Verilog.If t_cond t_ifT t_ifF)
| RawVerilog.Block body =>
  let* t_body := mapT tc_statement body in
  inr (Verilog.Block t_body)
}.

Equations tc_module_item {env} : RawVerilog.module_item -> result Verilog.module_item := {
| RawVerilog.AlwaysComb stmt =>
  let* t_stmt := tc_statement stmt in
  inr (Verilog.AlwaysComb t_stmt)
| RawVerilog.AlwaysFF stmt =>
  let* t_stmt := tc_statement stmt in
  inr (Verilog.AlwaysFF t_stmt)
| RawVerilog.Initial stmt =>
  let* t_stmt := tc_statement stmt in
  inr (Verilog.Initial t_stmt)
| RawVerilog.ConcurrentAssertion expr =>
  let* (_; t_expr) := tc_expr expr in
  let* t_expr' := cast_width "Non-1 width assertion" (Verilog.Logic 1) t_expr in
  inr (Verilog.ConcurrentAssertion t_expr')
}.

Equations tc_module_item_lst {env} : list RawVerilog.module_item -> result (list Verilog.module_item) := {
| [] => inr []
| (mi :: mis) =>
  let* t_mi := tc_module_item mi in
  let* t_mis := tc_module_item_lst mis in
  inr (t_mi :: t_mis)
}.

Definition check_zero_lsb (vdecl : RawVerilog.variable_declaration) : string + unit :=
  match RawVerilog.varDeclVectorDeclaration vdecl with
  | RawVerilog.Scalar => inr tt
  | RawVerilog.Vector msb 0 => inr tt
  | _ => inl "Invalid variable bounds (LSB must be 0)"%string
  end.

Fixpoint tc_variable_declarations (vdecls : list RawVerilog.variable_declaration) : string + Verilog.environment :=
  match vdecls with
  | [] => inr (fun _ => None)
  | vdecl :: vdecls =>
    check_zero_lsb vdecl ;;
    let* rest := tc_variable_declarations vdecls in
    let name := RawVerilog.varDeclName vdecl in
    match rest name with
    | Some _ => inl ("Duplicate variable declaration: " ++ name)%string
    | None =>
      inr (fun n => if String.eqb n name
        then Some (Verilog.Logic (RawVerilog.varDeclWidth vdecl))
        else rest n)
    end
  end.

Equations inputs_of_decls : list RawVerilog.variable_declaration -> list Var.t := {
  | [] => []
  | d :: ds with RawVerilog.varDeclPort d => {
    | Some PortIn => RawVerilog.variable_of_decl d :: inputs_of_decls ds
    | _ => inputs_of_decls ds
  }
}.

Equations outputs_of_decls : list RawVerilog.variable_declaration -> list Var.t := {
  | [] => []
  | d :: ds with RawVerilog.varDeclPort d => {
    | Some PortOut => RawVerilog.variable_of_decl d :: outputs_of_decls ds
    | _ => outputs_of_decls ds
  }
}.

Equations check_disjoint {A} `{Show A} `{forall (x y : A), DecProp (x = y)} (l1 l2 : list A) : A + (disjoint l1 l2) := {
  | [], l2 => inr (Forall_nil _)
  | (x :: xs), l2 with dec (In x l2), check_disjoint xs l2 => {
    | left _, _ => inl x
    | right _, inl msg => inl msg
    | right x_not_in, inr rest_disjoint => inr (Forall_cons x x_not_in rest_disjoint)
  }
}.

Definition map_inl {A B C} (f : A -> B) (s : A + C) : B + C :=
  match s with
  | inl x => inl (f x)
  | inr y => inr y
  end.

Definition sort_body {env} inputs (body : list (@Verilog.module_item env))
    : result { sorted & Verilog.module_items_sorted inputs sorted } :=
  match Sort.sort_module_items inputs body as result return
    Sort.sort_module_items inputs body = result -> _ with
  | Some sorted => fun Hsort => inr (sorted; Sort.sort_module_items_sorted _ _ _ Hsort)
  | None => fun _ => inl "Module not sortable"%string
  end eq_refl.

Definition tc_vmodule (m : RawVerilog.vmodule) : result { '(i, o) & Verilog.vmodule i o } :=
  traceBracket ("Typecheck " ++ RawVerilog.modName m) (
    let* modEnv := tc_variable_declarations (RawVerilog.modVariableDecls m) in
    let inputs := inputs_of_decls (RawVerilog.modVariableDecls m) in
    let outputs := outputs_of_decls (RawVerilog.modVariableDecls m) in
    let* t_modBody := @tc_module_item_lst modEnv (RawVerilog.modBody m) in
    let* modWfIODisjoint :=
      map_inl (fun var => (
        "Input/Output overlap: found '" ++ to_string var ++ "' in both" ++ newline ++
        "Inputs: " ++ to_string inputs ++ newline ++
        "Outputs: " ++ to_string outputs ++ newline
        )%string)
      (check_disjoint inputs outputs)
    in
    let* modWfInputsNoDup := assert_dec _ "Duplicate inputs"%string in
    let* modWfOutputsNoDup := assert_dec _ "Duplicate outputs"%string in
    let* (body; Hsorted) := sort_body (LocationSet.of_varset (VarSet.of_list inputs)) t_modBody in
    inr ((inputs, outputs); {|
        Verilog.modName := RawVerilog.modName m;
        Verilog.modEnv := modEnv;
        Verilog.modBody := body;
        Verilog.module_body_sorted := Hsorted;
        Verilog.modWfIODisjoint := modWfIODisjoint;
        Verilog.modWfInputsNoDup := modWfInputsNoDup;
        Verilog.modWfOutputsNoDup := modWfOutputsNoDup;
    |})
  )
.
End Typecheck.
