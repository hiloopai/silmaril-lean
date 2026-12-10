module

public import Silmaril.Logic.Isabelle.Logics.LK0.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Soundness

/-! # Pointwise soundness of the common LK0 sequent rules -/

public section

namespace Silmaril.Logic.Isabelle.Logics.LK0

variable {F : Type} {o : Ops F} {v : F → Prop}

theorem sequence_append (xs ys : List F) : sequence (xs ++ ys) = sequence xs ∘ sequence ys :=
  funext (fun _ => List.append_assoc ..)

theorem sequence_injective : Function.Injective (@sequence F) := by
  intro a b h
  simpa [sequence] using congrFun h []

theorem holds_iff_valid {M : Type*} (sat : M → F → Prop) (s : Sequent F) :
    (∀ m, Holds (sat m) s) ↔ Silmaril.Consequence.Gentzen.Valid sat s.1 s.2 := Iff.rfl

theorem step_sound (hv : ClassicalValuation o v) {r ps c}
    (h : Step o r ps c) (hp : ∀ s ∈ ps, Holds v s) : Holds v c :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.step_sound hv h hp

theorem locallySound {M : Type*} (sat : M → F → Prop)
    (hs : ∀ m, ClassicalValuation o (sat m)) :
    (system o).LocallySound (fun m => Holds (sat m)) :=
  fun m _ _ _ h hp => step_sound (hs m) h hp

end Silmaril.Logic.Isabelle.Logics.LK0
