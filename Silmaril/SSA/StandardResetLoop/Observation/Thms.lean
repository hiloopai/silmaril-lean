module

public import Silmaril.SSA.StandardResetLoop.Invariant.Defs
import Silmaril.Proofs.SSA.StandardResetLoop.Bind

/-! Composition, fresh representatives and the relation of sustained
progress to possible divergence in Neel Krishnaswami's nominal machine. -/

public section
namespace SSA.StandardResetLoop
open StandardReset Nom
variable {X Y : Type} {c : I.T X} {w : W} {f : X → I.T Y} {z i : Bool}

theorem may_bind {P} :
    May z (c.bind f) w i P ↔ May z c w i (fun j x v => May z (f x) v j P) :=
  Proofs.may_bind

theorem productive_bind :
    Productive (c.bind f) w ↔ Productive c w ∨ May true c w false (fun _ x v => Productive (f x) v) :=
  Proofs.productive_bind

variable [Nominal ℕ X] {S D : Finset ℕ} {P : Bool → X → W → Prop}

/-- Each successful test selects a nominal exit fresh for D, reusable
for all postconditions stable under permutations fixing D. -/
theorem select (h : May z c w i P) (s : Supports (↑S : Set ℕ) c) (D : Finset ℕ) :
    ∃ B x v j, I.M.Exits c w B x v ∧ Disjoint B D ∧ P j x v ∧
      ∀ Q, Stable D Q → Q j x v → May z c w i Q :=
  Proofs.select h s D

/-- Turning off the test recovers the ordinary possible finite exits. -/
theorem may_off (s : Supports (↑S : Set ℕ) c) (p : Stable D P) :
    May false c w i P ↔ ∃ B x v, I.M.Exits c w B x v ∧ Disjoint B D ∧ P i x v := by
  refine ⟨fun h => ?_,fun ⟨_,_,_,h,b,q⟩ => Proofs.raw_of_exit h b p q⟩
  obtain ⟨B,x,v,_,k,b,⟨rfl,q⟩,_⟩ := select (Proofs.raw_bit h) s D
  exact ⟨B,x,v,k,b,q⟩

theorem productive_diverges (s : Supports (↑S : Set ℕ) c) (h : Productive c w) :
    I.M.Diverges c w := Proofs.diverges s h

end SSA.StandardResetLoop
