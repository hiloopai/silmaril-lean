module

public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Library.Basic.Thms
public import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Proving the unannotated theorem in §6.4 of the Lem manual

The theorem and list equations are from rems-project/lem at
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
The local binding of (=) selects structural equality on all carriers.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Manual
open Core Elaboration
local instance : TypeModel := TypeModel.unit

def library := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
let (=) = unsafe_structural_equality",
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val (++) : forall 'a. list 'a -> list 'a -> list 'a
let rec (++) xs ys = match xs with
  | [] -> ys
  | x :: xs' -> x :: (xs' ++ ys)
end"]

def client := lem_files% ["manual.lem" => "open import Basic_classes List
theorem append_empty: forall l. l ++ [] = l
lemma constant: forall f. f true = f false"]

noncomputable section

/-- Supply full predicate quantification for Leibniz equality. Checking the
source does not evaluate the classical quantifier. -/
def rules : Rules := {Library.Basic.rules .hol with basis := Basis.on (@Indreln.Compile.quantifierModel .unit)}
def basic : Adapter rules .unit := fun _ i => Library.Basic.hooks (t := .hol) i.rules
  (some (includeThrough i.primitives (Basis.onSelf (@Indreln.Compile.quantifierModel .unit))))
def policy := rules.union (Recursion.Source.policy .hol) rfl
def hooks := (basic.combine (Recursion.Source.adapter .hol .unit) rfl).hooks
def imports := lem_link% library with policy .unit hooks
def linked := lem_after% imports client hooks

def goal := lem_goal% linked.development ["Manual", "append_empty"]
def bad := lem_goal% linked.development ["Manual", "constant"]

def eqRef := lem_export% imports.development ["Basic_classes", "unsafe_structural_equality"]
  Library.Basic.Op.structural.scheme
def appendRef := lem_export% imports.development ["List", "++"]
  ⟨1, let a := Ty.list (.param 0); a.arr (a.arr a)⟩

def cmp (A : HOL.Pointed) : A.carrier → A.carrier → Bool := eqRef.apply (fun _ => A)

def append (δ : TyEnv 1) : List (δ 0).carrier → List (δ 0).carrier → List (δ 0).carrier :=
  appendRef.apply δ

private def start := World.start policy .unit
private def data : @Sugar.Library .unit _ start.runtime :=
  ⟨start.dataIncludes rfl rfl, start.listsIncludes rfl rfl⟩
private def full : @Sugar.Full .unit _ start.runtime :=
  includeThrough (start.includes rfl rfl)
    (includeThrough (Basis.left _ _) (Basis.onSelf (@Indreln.Compile.quantifierModel .unit)))

private theorem cmp_eq (A : HOL.Pointed) :
    cmp A = (Library.Basic.structural data full).value start.runtime (fun _ => A) := by lem_rfl

theorem cmp_iff (A : HOL.Pointed) x y : cmp A x y = true ↔ x = y := by
  rw [cmp_eq]
  exact Library.Basic.structural_law data full (fun _ => A) x y

/-- Reify the two components of the structural fold once. The step
receives the stored tail and the function for that tail. -/
private def table {α : Type} (xs : List α) : List α × (List α → List α → List α) :=
  xs.foldr (fun x p => (x :: p.1, fun _ ys => x :: p.2 p.1 ys)) ([], fun _ ys => ys)

private theorem append_table (δ : TyEnv 1) xs ys : append δ xs ys = (table xs).2 xs ys := by lem_rfl

private theorem table_fst {α : Type} (xs : List α) : (table xs).1 = xs := by
  induction xs <;> simp_all [table]

theorem append_nil (δ : TyEnv 1) ys : append δ [] ys = ys := by lem_rfl

theorem append_cons (δ : TyEnv 1) x xs ys : append δ (x :: xs) ys = x :: append δ xs ys := by
  rw [append_table, append_table]
  change x :: (table xs).2 (table xs).1 ys = _
  rw [table_fst]

theorem append_eq (δ : TyEnv 1) xs ys : append δ xs ys = xs ++ ys :=
  Library.Lists.Equations.append_eq _ (append_nil δ) (append_cons δ) xs ys

theorem append_empty : goal.Holds := by
  lem_show ∀ (δ : TyEnv 1) (ρ : Fin 1 → List (δ 0).carrier),
    cmp ⟨List (δ 0).carrier, []⟩ (append δ (ρ 0) []) (ρ 0) = true
  intro δ ρ
  rw [cmp_iff, append_eq, List.append_nil]

def constantAt (A : HOL.Pointed) : Prop :=
  ∀ ρ : Fin 1 → Bool → A.carrier, cmp A (ρ 0 true) (ρ 0 false) = true

theorem constant_view : bad.Holds = (∀ δ : TyEnv 1, constantAt (δ 0)) := by lem_rfl

theorem constant_unit : constantAt ⟨Unit, ()⟩ :=
  fun _ => (cmp_iff _ _ _).mpr rfl

theorem constant_false : ¬bad.Holds := by
  rw [constant_view]
  intro h
  exact Bool.noConfusion ((cmp_iff _ _ _).mp (h (fun _ => ⟨Bool, false⟩) (fun _ x => x)))

attribute [local irreducible] linked

open Development in
theorem append_empty_hol4 (V : HOL4.FromLem.Family.Supply) :
    ((hol4 V).I.obj (adapted linked.development)).Entails ∅
      (HOL4.FromLem.Family.sentence V goal.claim.sentence) :=
  (obligation_target_iff goal ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mp append_empty

open Development in
theorem constant_invalid : ¬ (isabelle.I.obj (adapted linked.development)).Entails ∅
    (ToIsabelle.translate bad.claim.sentence) :=
  fun h => constant_false ((obligation_target_iff bad (toIsabelle.ρ.app _) (isabelle_expansive _)).mpr h)

end
end Silmaril.Logic.Lem.Shallow.Manual
