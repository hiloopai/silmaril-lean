module

public import Silmaril.SSA.Krishnaswami.Dom.Lfp.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Dom.Lfp

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/Lfp.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Dom

open OmegaCompletePartialOrder

variable {α β : Type*} [OmegaCompletePartialOrder α] [OrderBot α]
  [OmegaCompletePartialOrder β] [OrderBot β]

omit [OrderBot β] in
/-- Induction on the iterates, for a property `u · ≤ b` with `u` ω-continuous. -/
theorem lfp_induct {F : α → α} (hF : Monotone F) {u : α → β} (hu : ωScottContinuous u) {b : β}
    (h0 : u ⊥ ≤ b) (hstep : ∀ φ, u φ ≤ b → u (F φ) ≤ b) : u (lfp F) ≤ b :=
  proof_lfp_induct hF hu h0 hstep

/-- `lfp F` is below every prefixed point. -/
theorem lfp_le {F : α → α} (hF : Monotone F) {a : α} (ha : F a ≤ a) : lfp F ≤ a :=
  proof_lfp_le hF ha

/-- `lfp F` is a fixed point of an ω-continuous `F`. -/
theorem lfp_fix {F : α → α} (hF : ωScottContinuous F) : F (lfp F) = lfp F :=
  proof_lfp_fix hF

/-- Fusion: a strict ω-continuous map that commutes with the two functions takes the least
fixed point of one to that of the other. -/
theorem lfp_fusion {F : α → α} {G : β → β} (hF : ωScottContinuous F) (hG : ωScottContinuous G)
    {u : α → β} (hu : ωScottContinuous u) (h0 : u ⊥ = ⊥) (hcomm : ∀ φ, u (F φ) = G (u φ)) :
    u (lfp F) = lfp G :=
  proof_lfp_fusion hF hG hu h0 hcomm

end SSA.Dom
