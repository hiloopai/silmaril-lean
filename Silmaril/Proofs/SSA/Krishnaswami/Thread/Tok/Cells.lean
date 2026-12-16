module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Cells.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Tok.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

namespace LCell

variable {Fml : Type*}

local notation "J" => fun (a b c : LCell _) => a.fml = b.fml ∧ c.fml = a.fml ∧
  c.q = a.q + b.q ∧ ¬ (a.held = true ∧ b.held = true) ∧ c.held = (a.held || b.held)

theorem proof_cjoin_assoc :
    ∀ {a b c ab abc : LCell Fml}, J a b ab → J ab c abc →
      ∃ bc, J b c bc ∧ J a bc abc := by
  rintro a b c ab abc ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
  have hq : b.q + c.q ≤ 1 := by
    have := abc.le
    have := a.pos
    linarith
  refine ⟨⟨b.q + c.q, b.held || c.held, b.fml, add_pos b.pos c.pos, hq⟩,
    ⟨?_, rfl, rfl, ?_, rfl⟩, ⟨h1, k2.trans h2, ?_, ?_, ?_⟩⟩
  · rw [← h1, ← h2, k1]
  · rintro ⟨hb, hc⟩
    exact k4 ⟨by rw [h5, hb, Bool.or_true], hc⟩
  · rw [k3, h3, add_assoc]
  · rintro ⟨ha, hbc⟩
    rcases Bool.or_eq_true_iff.1 hbc with hb | hc
    · exact h4 ⟨ha, hb⟩
    · exact k4 ⟨by rw [h5, ha, Bool.true_or], hc⟩
  · rw [k5, h5, Bool.or_assoc]

theorem proof_cjoin_cancel :
    ∀ {a a' g c : LCell Fml}, J a g c → J a' g c → a = a' := by
  rintro a a' g c ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩
  refine LCell.ext (by linarith) ?_ (h2.symm.trans k2)
  cases hg : g.held
  · rw [hg, Bool.or_false] at h5 k5
    exact h5.symm.trans k5
  · have ha : a.held = false := by
      cases h : a.held
      · rfl
      · exact (h4 ⟨h, hg⟩).elim
    have ha' : a'.held = false := by
      cases h : a'.held
      · rfl
      · exact (k4 ⟨h, hg⟩).elim
    rw [ha, ha']

end LCell

end SSA
