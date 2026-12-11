module

public import Silmaril.Logic.Lem.Library.Collections.Client.Image.Source
import all Silmaril.Logic.Lem.Library.Collections.Client.Image.Source
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Recursion.Iteration.Sets.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Predicates

/-! # Recover the comprehension and the initial test of the original assertion -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Image.Proofs
open Core Elaboration Client.Proofs Recursion.Iteration
open scoped Shallow
set_option maxRecDepth 60000
attribute [local irreducible] linked prepared imageRef goal
noncomputable section
variable (isa : Bool)

-- The display is the union of the singletons over the restricted input.
open Classical in
private def expand {α β : Type} (f : α → β) (s : α → Bool) (y : β) : Bool :=
  notB (decide (∀ x, (if s x then notB (single (f x) y) else true) = true))

private theorem expand_iff {α β : Type} (f : α → β) (s : α → Bool) (y : β) :
    expand f s y = true ↔ ∃ x, s x = true ∧ f x = y := by
  classical
  simp [expand, notB, Client.Proofs.single, eqAll_iff]

section
variable (δ : TyEnv 2) (d e : Bool) (f : (δ 0).carrier → (δ 1).carrier) (s : (δ 0).carrier → Bool)

private theorem image_view : applied isa δ d e f s = expand f s := by cases isa <;> lem_rfl

theorem image_iff (y : (δ 1).carrier) :
    applied isa δ d e f s y = true ↔ ∃ x, s x = true ∧ f x = y := by
  rw [image_view]
  exact expand_iff f s y
end

private abbrev Pred := Nat → Bool
private def empty : Pred := fun _ => false

open Classical in
private def test : Loop Pred :=
  ⟨fun x => decide (Collections.Sets.elements (expand id x) ⊆ Collections.Sets.elements x),
    fun x y => expand id x y || x y⟩

private theorem done : test.stop empty = true := by
  classical
  apply decide_eq_true
  intro y yes
  obtain ⟨x, h, _⟩ := (expand_iff id empty y).mp yes
  cases h

private def statement (D : TypeModel) (q : ForallNat) : Prop :=
  ∀ (δ : TyEnv 0) (_ : @Env 0 0 D δ Fin.elim0),
    eqAll (test.complete q (fun _ => empty) empty) empty = true

private theorem valid (D : TypeModel) (q : ForallNat) : statement D q :=
  fun _ _ => (eqAll_iff _ _).mpr (test.completes q _ _ _ (.done done))

private theorem view :
    Shallow.originHolds (goal isa).claim =
      statement (linked isa).prepared.types (Recursion.Iteration.Sets.allNat isa) := by
  cases isa <;> lem_rfl

theorem holds : (goal isa).Holds := (goal isa).via (valid _ _) (view isa)

end
end Silmaril.Logic.Lem.Library.Collections.Client.Image.Proofs
