module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Branches.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Branches

/-! # Agreement at a native specialization of the principal saved method -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
open Core
variable {w : Elaboration.World} {F : Fragment} {a b c d : Ty 0}
  (L : Inputs w) (z : Saved L) (P : Profile F a b c d) (K M : @Model w.types F)

/-- Only the four injections and the two tokens need alignment in advance.
The conclusion equates higher-order functions on their entire domains. -/
theorem Profile.equations_iff (ok : w.rules.isSome) (h : P.Coordinates L K) :
    (∀ b ∈ P.branches, b.Holds K) ↔ P.cmp.value K = sumAt L z a b c d :=
  Proofs.equations_iff L z P K ok h

theorem Slot.agrees_iff (x : Slot F a) :
    x.value K = x.value M ↔ AgreesAt K M x.ref := by
  cases x with | mk r h => cases h; rfl

theorem Profile.agrees_iff (ok : w.rules.isSome) (h : P.Coordinates L M)
    (saved : P.cmp.value M = sumAt L z a b c d)
    (constructors : ∀ r ∈ P.base, AgreesAt K M r) :
    (∀ b ∈ P.branches, b.Holds K) ↔ AgreesAt K M P.cmp.ref := by
  rw [P.equations_iff L z K ok (Proofs.coordinates L P K M h constructors), ← saved]
  exact P.cmp.agrees_iff K M

/-- At any ground substitution this gives equality at the saved principal
reference, including both higher-order arguments. -/
theorem principal_iff (ok : w.rules.isSome) (K : @Model w.types w.frag) (a b c d : Ty 0)
    (constructors : ∀ r ∈ (Profile.source L z a b c d).base, AgreesAt K w.runtime r) :
    (∀ e ∈ (Profile.source L z a b c d).branches, e.Holds K) ↔
      AgreesAt K w.runtime ⟨sig, z.sym, args₄ a b c d⟩ :=
  (Profile.source L z a b c d).agrees_iff L z K w.runtime ok ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl constructors

theorem substitution_iff (ok : w.rules.isSome) (K : @Model w.types w.frag) (σ : Fin 4 → Ty 0)
    (constructors : ∀ r ∈ (Profile.source L z (σ 0) (σ 1) (σ 2) (σ 3)).base, AgreesAt K w.runtime r) :
    (∀ e ∈ (Profile.source L z (σ 0) (σ 1) (σ 2) (σ 3)).branches, e.Holds K) ↔
      AgreesAt K w.runtime ⟨sig, z.sym, σ⟩ := by
  rw [principal_iff L z ok K _ _ _ _ constructors]
  rw [show args₄ (σ 0) (σ 1) (σ 2) (σ 3) = σ by funext ⟨i, hi⟩; rcases i with _|_|_|_|i <;> first | rfl | omega]

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
