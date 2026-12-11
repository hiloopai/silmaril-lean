module

public import Silmaril.Logic.Lem.Classes.Adapter.Assoc.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Assoc.Proofs
open Core
open scoped Shallow
open Recursion.Spine.Ordered.Qualified.Lists (Dict select)
set_option maxRecDepth 60000
noncomputable section

variable (isa inlineEq : Bool) (δ : TyEnv 2)
open Library.Structural Standard.Variant

private def opt := (Maybe.header []).self Datatype.Adapter.anchor 0
private def nilTy : Scheme := ⟨1, opt⟩
private def hitTy : Scheme := ⟨1, .arr (.param 0) opt⟩

private theorem constructors {w : Elaboration.World} {D : TypeModel} {o : List TypeCtor}
    (E : Exported w (Maybe.schema o)) (e : w.types = D) (α : TyEnv 1)
    (n : w.frag.Const nilTy) (hn : w.lookup ["Maybe", "Nothing"] = some ⟨nilTy, n⟩)
    (j : w.frag.Const hitTy) (hj : w.lookup ["Maybe", "Just"] = some ⟨hitTy, j⟩) :
    let pack := Maybe.pack (e ▸ E.layout) α
    w.runtimeAt e _ n α = pack none ∧ ∀ x, w.runtimeAt e _ j α x = pack (some x) := by
  cases e
  constructor
  · exact E.atSymbol (i := (0 : Fin 1)) (c := (0 : Fin 2)) (x := "Nothing") rfl rfl hn α (fun i : Fin 0 => i.elim0)
  · intro x
    exact E.atSymbol (i := (0 : Fin 1)) (c := (1 : Fin 2)) (x := "Just") rfl rfl hj α (fun _ => x)

private def nothing := (Shallow.value? (program isa inlineEq).development ["Maybe", "Nothing"] nilTy).get
  (by cases isa <;> cases inlineEq <;> lem_rfl)

private def just := (Shallow.value? (program isa inlineEq).development ["Maybe", "Just"] hitTy).get
  (by cases isa <;> cases inlineEq <;> lem_rfl)

private def construct : Option (δ 1).carrier → @Val _ (plan isa inlineEq).types δ result
  | none => (nothing isa inlineEq).apply (fun _ => δ 1)
  | some x => (just isa inlineEq).apply (fun _ => δ 1) x

private theorem construct_eq (y : Option (δ 1).carrier) :
    construct isa inlineEq δ y = rep isa inlineEq δ y := by
  have hn : (nothing isa inlineEq).key = ["Maybe", "Nothing"] := by cases isa <;> cases inlineEq <;> lem_rfl
  have hj : (just isa inlineEq).key = ["Maybe", "Just"] := by cases isa <;> cases inlineEq <;> lem_rfl
  let w := (program isa inlineEq).development.world
  have h := constructors (variant isa inlineEq).property (program isa inlineEq).development.files.extension.types_eq
    (fun _ => δ 1) (nothing isa inlineEq).symbol ((congrArg w.lookup hn.symm).trans (nothing isa inlineEq).found)
    (just isa inlineEq).symbol ((congrArg w.lookup hj.symm).trans (just isa inlineEq).found)
  cases y
  · exact h.1
  · exact h.2 _

private abbrev Table (α β R : Type) := List (α × β) × (Dict α → α → List (α × β) → R)

private def table (xs : List ((δ 0).carrier × (δ 1).carrier)) :
    Table (δ 0).carrier (δ 1).carrier (@Val _ (plan isa inlineEq).types δ result) :=
  xs.foldr (fun x p => (x :: p.1, fun d k _ =>
    if select isa inlineEq (fun _ => δ 0) d k x.1
    then construct isa inlineEq δ (some x.2) else p.2 d k p.1)) ([], fun _ _ _ => construct isa inlineEq δ none)

variable (d : Dict (δ 0).carrier) (k : (δ 0).carrier) (xs : List ((δ 0).carrier × (δ 1).carrier))

private theorem code :
    (lookup isa inlineEq).apply δ d k xs = (table isa inlineEq δ xs).2 d k xs := by
  cases isa <;> cases inlineEq <;> lem_rfl

private theorem computes (ys : List ((δ 0).carrier × (δ 1).carrier)) :
    (table isa inlineEq δ xs).2 d k ys =
      rep isa inlineEq δ (Library.Lists.Equality.lookupBy (select isa inlineEq (fun _ => δ 0) d) k xs) := by
  induction xs generalizing ys with
  | nil => exact construct_eq isa inlineEq δ none
  | cons x xs ih =>
    let p := table isa inlineEq δ xs
    change (if select isa inlineEq (fun _ => δ 0) d k x.1 then construct isa inlineEq δ (some x.2)
      else (table isa inlineEq δ xs).2 d k p.1) = _
    rw [ih, construct_eq]
    simp only [Library.Lists.Equality.lookupBy, List.find?_cons]
    cases select isa inlineEq (fun _ => δ 0) d k x.1 <;> rfl

theorem value :
    (lookup isa inlineEq).apply δ d k xs =
      rep isa inlineEq δ (Library.Lists.Equality.lookupBy (select isa inlineEq (fun _ => δ 0) d) k xs) :=
  (code ..).trans (computes isa inlineEq δ d k xs xs)

open Library.Lists.Equality

theorem firstHit {α β : Type} (eq : α → α → Bool) (k a : α) (v : β) (l r : List (α × β))
    (miss : ∀ p ∈ l, eq k p.1 = false) (hit : eq k a = true) :
    lookupBy eq k (l ++ (a, v) :: r) = some v := by
  have no : l.find? (fun p => eq k p.1) = none := by simpa using miss
  simp [lookupBy, List.find?_append, no, hit]

theorem miss {α β : Type} (eq : α → α → Bool) (k : α) (xs : List (α × β)) :
    lookupBy eq k xs = none ↔ ∀ p ∈ xs, eq k p.1 = false := by
  simp [lookupBy]

end
end Silmaril.Logic.Lem.Classes.Adapter.Assoc.Proofs
