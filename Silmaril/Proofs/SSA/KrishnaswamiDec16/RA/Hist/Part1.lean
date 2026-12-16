module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Hist.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Hist.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom

namespace RAV

namespace Hist

variable {𝔸 : Type}

theorem proof_ext_toHist {h h' : Hist 𝔸} (e : h.toHist = h'.toHist) : h = h' := by
  obtain ⟨H, _, _⟩ := h
  obtain ⟨H', _, _⟩ := h'
  have e' : H = H' := e
  subst e'
  rfl

theorem proof_le_lastTs {h : Hist 𝔸} {t : ℕ} (ht : h.msg t ≠ none) : t ≤ h.lastTs :=
  (Classical.choose_spec h.exists_last).2 t ht

theorem proof_lastTs_eq {h : Hist 𝔸} {T : ℕ} (hT : h.msg T ≠ none)
    (hmax : ∀ t, h.msg t ≠ none → t ≤ T) : h.lastTs = T :=
  Nat.le_antisymm (hmax _ h.msg_lastTs_ne) (proof_le_lastTs hT)

theorem proof_msg_lastTs (h : Hist 𝔸) : h.msg h.lastTs = some h.last := (Option.some_get _).symm

theorem proof_last_eq {h : Hist 𝔸} {T : ℕ} {e : Val 𝔸 × RA.View 𝔸} (hT : h.msg T = some e)
    (hmax : ∀ t, h.msg t ≠ none → t ≤ T) : h.last = e := by
  have hl : h.lastTs = T := proof_lastTs_eq (by rw [hT]; exact Option.some_ne_none e) hmax
  have := h.proof_msg_lastTs
  rw [hl, hT] at this
  exact (Option.some.inj this).symm

end Hist

end RAV

end SSA
