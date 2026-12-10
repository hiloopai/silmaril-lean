module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Shallow.Manual
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The two independent list domains of length_spec

Selected declarations of Bool, Basic_classes, Num and List at
rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
The import lists are local. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.LengthClaims
open Core

def files := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end",
  "basic_classes.lem" => "open import Bool
class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
let inline {hol;isabelle} (=)  = unsafe_structural_equality",
  "num.lem" => "open import Bool Basic_classes
class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
class ( NumAdd 'a )\x20
  val (+) [`numAdd`] : 'a -> 'a -> 'a
end
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
val natEq : nat -> nat -> bool
let inline natEq = unsafe_structural_equality
instance (Eq nat)
  let (=) = natEq
  let (<>) n1 n2 = not (natEq n1 n2)
end
val natAdd : nat -> nat -> nat
instance (NumAdd nat)
  let (+) = natAdd
end",
  "list.lem" => "open import Bool Basic_classes Num
val (::) : forall 'a. 'a -> list 'a -> list 'a
val length : forall 'a. list 'a -> nat
let rec length l =
  match l with
    | [] -> 0
    | x :: xs -> length xs + 1
  end
lemma length_spec: ((length [] = 0) && (forall x xs. length (x :: xs) = length xs + 1))"]

noncomputable section
def linked := lem_standard% files .hol with Standard.fullPredicates
def goal := lem_goal% linked.development ["List", "length_spec"]
theorem scopes : goal.claim.body.params.length = 2 ∧ goal.claim.body.locals = [] :=
  ⟨by lem_rfl, by lem_rfl⟩

def isa := lem_standard% files .isabelle with Standard.fullPredicates
def isaGoal := lem_goal% isa.development ["List", "length_spec"]
theorem isaScopes : isaGoal.claim.body.params.length = 2 ∧ isaGoal.claim.body.locals = [] :=
  ⟨by lem_rfl, by lem_rfl⟩

/-- Even a determined numeral type needs a registered conversion. -/
def missing := lem_files% ["bad.lem" => "val observe : forall 'a. list 'a -> bool
let observe xs = true
val (=) : bool -> bool -> bool
let (=) x y = true
lemma bad: 0 = observe []"]

example : (Standard.linkFiles .hol missing.val (some Standard.fullPredicates)).isOk = false :=
  by lem_rfl

/- The selected scalar interpretation can be transported between
propositionally equal carrier tables. For direct conversion of the ML
equations, compose the same library components on one scalar table.
The following proofs refer to these separate links. -/
namespace Shared
open Elaboration
abbrev base := TypeModel.unit.bind Sugar.Sets.head Sugar.Sets.meaning
abbrev D := Library.Scalar.types base
theorem sets : Sugar.Sets.Realizes D := Sugar.Sets.realizes_bind .unit

def basicRules (t : Surface.Target) : Rules :=
  {Library.Basic.rules t with basis := Basis.on (@Indreln.Compile.quantifierModel D)}
def basic (t : Surface.Target) : Adapter (basicRules t) D := fun _ i =>
  Library.Basic.hooks (t := t) i.rules
    (some (includeThrough i.primitives (Basis.onSelf (@Indreln.Compile.quantifierModel D))))

def primitives (t : Surface.Target) :
    Adapter ((Classes.Adapter.rules t).union (Library.Adapter.rules t base) rfl) D := fun r i =>
  let cls := (Component.left (a := Classes.Adapter.rules t) (b := Library.Adapter.rules t base) rfl).trans i
  let lib := (Component.right (a := Classes.Adapter.rules t) (b := Library.Adapter.rules t base) rfl).trans i
  (Classes.Adapter.numerals cls lib rfl).orElse
    ((Library.Adapter.adapter t base r lib).orElse (Classes.Adapter.adapter t D 512 r cls))

def policy (t : Surface.Target) :=
  let syntaxPart := (Recursion.Source.adapter t D).combine (Sugar.Adapter.logical t sets) rfl
  let decls := (basic t).combine (Directives.Linker.adapter t D) rfl
  ((primitives t).combine syntaxPart rfl).combine decls rfl

def linked := lem_link% files with _ D (policy .hol).hooks
def goal := lem_goal% linked.development ["List", "length_spec"]
def ref := lem_export% linked.development ["List", "length"] ⟨1, .arr (.list (.param 0)) .nat⟩
def length (A : HOL.Pointed) : List A.carrier → Nat := ref.apply (fun _ => A)

private def table {α : Type} (xs : List α) : List α × (List α → Nat) :=
  xs.foldr (fun x p => (x :: p.1, fun _ => p.2 p.1 + 1)) ([], fun _ => 0)

private theorem length_table (A : HOL.Pointed) xs : length A xs = (table xs).2 xs := by lem_rfl

def cmp : Nat → Nat → Bool := Manual.cmp ⟨Nat, 0⟩
def conj : Bool → Bool → Bool :=
  lem_at% (lem_export% linked.development ["Bool", "&&"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []

open Classical in
def allT {α : Type} (f : α → Bool) := decide (∀ x, f x = true)

attribute [local irreducible] linked length conj
def native : Prop :=
  ∀ (δ : TyEnv 2) (_ : @Env 2 0 D δ Fin.elim0),
    conj (cmp (length (δ 0) []) 0)
      (allT fun x => allT fun xs => cmp (length (δ 1) (x :: xs)) (length (δ 1) xs + 1)) = true

private theorem table_fst {α : Type} (xs : List α) : (table xs).1 = xs := by
  induction xs <;> simp_all [table]

theorem length_nil (A : HOL.Pointed) : length A [] = 0 := by lem_rfl

theorem length_cons (A : HOL.Pointed) x xs : length A (x :: xs) = length A xs + 1 := by
  rw [length_table, length_table]
  change (table xs).2 (table xs).1 + 1 = _
  rw [table_fst]

theorem length_eq (A : HOL.Pointed) xs : length A xs = xs.length :=
  Library.Lists.Equations.length_eq _ (length_nil A) (length_cons A) xs

private theorem cmp_self (n : Nat) : cmp n n = true :=
  (Manual.cmp_iff ⟨Nat, 0⟩ n n).mpr rfl

private theorem conj_true : conj true true = true := by lem_rfl

theorem native_holds : native := by
  intro δ _
  simp only [length_nil, length_cons, cmp_self, allT, implies_true, decide_true, conj_true]

theorem length_spec : goal.Holds := by
  lem_show native
  exact native_holds

def isa := lem_link% files with _ D (policy .isabelle).hooks
def isaGoal := lem_goal% isa.development ["List", "length_spec"]

theorem length_spec_isabelle : isaGoal.Holds := by
  lem_show native
  exact native_holds

end Shared
end
end Silmaril.Logic.Lem.Shallow.LengthClaims
