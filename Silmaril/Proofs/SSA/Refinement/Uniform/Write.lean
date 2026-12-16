module

public import Silmaril.SSA.Refinement.Uniform.Clock.Thms

/-!
# The frame law of the history update

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

theorem clock_supp (a : Clock) : supp (𝔸 := ℤ) a = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))

theorem w1 : NomSepAlg.W1 ℤ World := by
  have h : NomSepAlg.W1 ℤ Clock := fun a b c _ => by simp [clock_supp]
  exact invariant.w1 (prodAlg_W1 FMap.w1 (prodAlg_W1 h h))

theorem supp_world (w : World) : supp (𝔸 := ℤ) w = supp w.val.1 := by
  rw [invariant.supp_val, supp_prod, supp_prod, clock_supp, clock_supp]
  simp

theorem advance_val {w : World} (hw : w.val.2.1.n ≠ 0) :
    (advance w).val = (w.val.1, ⟨w.val.2.1.n + 1⟩, w.val.2.2) := by
  simp only [advance, ite_eq_right_iff.mpr (fun eq => (hw eq).elim)]

theorem advance_supp (w : World) : supp (𝔸 := ℤ) (advance w) = supp w := by
  rw [supp_world, supp_world]
  rfl

theorem advance_smul (π : FinPerm ℤ) (w : World) : π • advance w = advance (π • w) := rfl

variable {h g w z : World} {i : ℕ} {k : ℤ} {v : Rank ⊕ ℤ}

theorem writer_of_join (hw : h.val.2.1.n = i + 1) (hj : Join h g w) :
    w.val.2.1.n = i + 1 := by
  have e : (h.val.2.1.n = 0 ∨ g.val.2.1.n = 0) ∧ h.val.2.1.n + g.val.2.1.n = w.val.2.1.n := hj.2.1
  omega

theorem advance_join (hw : h.val.2.1.n = i + 1) (hj : Join h g w) :
    Join (advance h) g (advance w) := by
  have e := writer_of_join hw hj
  change Join (advance h).val g.val (advance w).val
  rw [advance_val (by omega), advance_val (by omega)]
  have hg : g.val.2.1.n = 0 := hj.2.1.1.resolve_left (by omega)
  exact ⟨hj.1, ⟨.inr hg, by dsimp; omega⟩, hj.2.2⟩

theorem can_write (hw : w.val.2.1.n = i + 1) (hk : k ∉ supp (𝔸 := ℤ) w) :
    ∃ z, Writes w k i v z := by
  have hm := w.property.1
  have e := advance_val (w := w) (by omega)
  let updated : State := (w.val.1.insert k ⟨(i, v)⟩, ⟨w.val.2.1.n + 1⟩, w.val.2.2)
  have valid : Checked updated := by
    refine ⟨.inr (by dsimp [updated]; omega), ?_⟩
    intro a b j x y lt hx hy
    dsimp only [updated] at lt hx hy
    have old : ∀ a j x, j < w.val.2.2.n →
        (w.val.1.insert k ⟨(i, v)⟩).val a = some ⟨(j, x)⟩ → w.val.1.val a = some ⟨(j, x)⟩ := by
      intro a j x small hit
      by_cases ha : a = k
      · subst a
        rw [FMap.val_insert_self] at hit
        have eq : i = j := congrArg (fun z => z.val.1) (Option.some.inj hit)
        omega
      · rwa [FMap.val_insert_of_ne _ ha] at hit
    exact w.property.2 _ _ _ _ _ lt (old _ _ _ (by omega) hx) (old _ _ _ lt hy)
  refine ⟨⟨updated, valid⟩, hw, ?_⟩
  change Join (ticket k (i, v)).val (advance w).val updated
  rw [e]
  have hd : k ∉ w.val.1.dom := fun h => hk ((supp_world w).symm ▸ FMap.dom_subset_supp _ h)
  exact ⟨join_comm (FMap.join_single_of_not_mem hd), ⟨.inl rfl, Nat.zero_add _⟩, ⟨.inl rfl, Nat.zero_add _⟩⟩

theorem writes_split (hh : h.val.2.1.n = i + 1) (hj : Join h g w) (wr : Writes w k i v z) :
    ∃ r, Writes h k i v r ∧ Join r g z := by
  obtain ⟨r, new, whole⟩ := join_assoc (join_comm (advance_join hh hj)) (join_comm wr.2)
  exact ⟨r, ⟨hh, join_comm new⟩, join_comm whole⟩

theorem writes_frame (hj : Join h g w) (wr : Writes h k i v z) (hk : k ∉ supp (𝔸 := ℤ) w) :
    ∃ z', Writes w k i v z' ∧ Join z g z' := by
  obtain ⟨z', wr'⟩ := can_write (v := v) (writer_of_join wr.1 hj) hk
  obtain ⟨x, wx, hx⟩ := writes_split wr.1 hj wr'
  exact ⟨z', wr', (join_func wx.2 wr.2) ▸ hx⟩

end Proofs

end SSA.Refinement.Uniform
