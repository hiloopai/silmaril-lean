module

public import Silmaril.SSA.Krishnaswami.Dom.Lfp.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/Lfp.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Dom

open OmegaCompletePartialOrder

variable {α β : Type*} [OmegaCompletePartialOrder α] [OrderBot α]
  [OmegaCompletePartialOrder β] [OrderBot β]

omit [OrderBot β] in
theorem proof_lfp_induct {F : α → α} (hF : Monotone F) {u : α → β} (hu : ωScottContinuous u) {b : β}
    (h0 : u ⊥ ≤ b) (hstep : ∀ φ, u φ ≤ b → u (F φ) ≤ b) : u (lfp F) ≤ b := by
  rw [lfp_eq F hF, hu.map_ωSup]
  apply ωSup_le
  intro n
  change u (iterChain F hF n) ≤ b
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [iterChain_succ]
    exact hstep _ ih

theorem proof_lfp_le {F : α → α} (hF : Monotone F) {a : α} (ha : F a ≤ a) : lfp F ≤ a :=
  proof_lfp_induct (u := id) hF ωScottContinuous.id bot_le fun _ h => (hF h).trans ha

theorem proof_lfp_fix {F : α → α} (hF : ωScottContinuous F) : F (lfp F) = lfp F := by
  have hm := hF.monotone
  apply le_antisymm
  · rw [lfp_eq F hm, hF.map_ωSup]
    apply ωSup_le
    intro n
    change F (iterChain F hm n) ≤ _
    rw [← iterChain_succ F hm n]
    exact le_ωSup _ _
  · rw [lfp_eq F hm]
    apply ωSup_le
    intro n
    cases n with
    | zero => exact bot_le
    | succ n =>
      rw [iterChain_succ]
      exact hm (le_ωSup _ _)

theorem proof_lfp_fusion {F : α → α} {G : β → β} (hF : ωScottContinuous F) (hG : ωScottContinuous G)
    {u : α → β} (hu : ωScottContinuous u) (h0 : u ⊥ = ⊥) (hcomm : ∀ φ, u (F φ) = G (u φ)) :
    u (lfp F) = lfp G := by
  apply le_antisymm
  · refine proof_lfp_induct hF.monotone hu (h0 ▸ bot_le) fun φ h => ?_
    rw [hcomm, ← proof_lfp_fix hG]
    exact hG.monotone h
  · apply proof_lfp_le hG.monotone
    rw [← hcomm, proof_lfp_fix hF]

end SSA.Dom
