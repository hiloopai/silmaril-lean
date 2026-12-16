module

public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Pool

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {r r' : Reserve A Fam Fml} {k l : A} {t : ℕ} {h : Hist A}
  {p q p' : APart A Fam Fml} {V V' : RA.View A} {e : Val A × RA.View A}

theorem has_unique {h' : Hist A} (j : Join (hpt Fam Fml k h) q p)
    (eq : p.1.1.val k = some ⟨h'⟩) : h' = h :=
  congrArg Excl.val (Option.some.inj (eq.symm.trans (hpt_sub ⟨_, join_comm j⟩)))

private theorem published (j : Join (hpt Fam Fml k h) q (r.part k)) :
    publication r k = h.lastVw := by
  rw [publication, hpt_sub ⟨_, join_comm j⟩]
  rfl

private theorem stored_at (a : A) (u : Axis Fam Fml) (ne : k ≠ l) (live : k ∈ r.locs) :
    stored a u l t r = stored a u l t ⟨r.locs.erase k, r.part⟩ +
      below l t (publication r k) (mass a u (r.part k)) := by
  unfold stored publication
  rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨ne, live⟩),
    show (r.locs.erase l).erase k = (r.locs.erase k).erase l by ext j; simp [and_left_comm]]

private theorem off (a : A) (u : Axis Fam Fml) {s : Finset A} (notin : k ∉ s.erase l) :
    stored a u l t ⟨s, Function.update r.part k p⟩ = stored a u l t ⟨s, r.part⟩ := by
  unfold stored publication
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Function.update_of_ne (show j ≠ k from fun eq => notin (eq ▸ hj))]

private theorem new_at (a : A) (u : Axis Fam Fml) {s : Finset A} (ne : k ≠ l)
    (live : k ∈ s) (dep : Join (hpt Fam Fml k h) q p) :
    stored a u l t ⟨s, Function.update r.part k p⟩ =
      stored a u l t ⟨s.erase k, r.part⟩ + below l t h.lastVw (mass a u p) := by
  let r' : Reserve A Fam Fml := ⟨s, Function.update r.part k p⟩
  have j : Join (hpt Fam Fml k h) q (r'.part k) := by simpa [r'] using dep
  change stored a u l t r' = _
  rw [stored_at a u ne (r := r') live, published j]
  simp only [r', Function.update_self]
  rw [off a u (by simp)]

/-- At any surviving non-last entry the low-view total cannot increase.
At the tested location itself an update moves both outputs strictly
above *every* old timestamp. At other locations it joins both views. -/
theorem change {D : Finset A} (ch : Change r p V r' p' V') (grow : V ≤ V')
    (fresh : ∀ k ∈ r'.locs, k ∉ r.locs → k ∉ D)
    (live : r'.Has l h) (msg : h.msg t = some e) (notLast : t ≠ h.lastTs) :
    (∃ h₀, r.Has l h₀ ∧ h₀.msg t = some e) ∧
    ∀ a ∈ D, ∀ u, below l t V' (mass a u p') + stored a u l t r' ≤
      below l t V (mass a u p) + stored a u l t r := by
  obtain ⟨hl, hh⟩ := live
  cases ch with
  | @alloc k Q n hn v ρ rest _ fl out split token dep =>
    have ne : l ≠ k := by
      intro eq
      subst l
      simp only [Function.update_self] at hh
      obtain rfl := has_unique dep hh
      apply notLast
      rw [Hist.lastTs_one]
      exact Hist.one_msg_ne hn _ (msg.trans_ne (Option.some_ne_none _))
    simp only [Function.update_of_ne ne] at hh
    refine ⟨⟨h, ⟨(Finset.mem_insert.1 hl).resolve_left ne, hh⟩, msg⟩, fun a ha u => ?_⟩
    have ak : a ≠ k := fun eq => fresh k (Finset.mem_insert_self ..) out (eq ▸ ha)
    rw [new_at a u ne.symm (Finset.mem_insert_self ..) dep, Finset.erase_insert out,
      Hist.lastVw_one, mass_add a u token, mass_add a u dep, acell_fresh a u ak,
      hpt_fresh a u ak, add_zero, zero_add]
    have le := below_le l t grow (mass_nonneg a u p) le_rfl
    rw [mass_add a u split, below_add] at le
    rw [mass_add a u split]
    dsimp only at *
    linarith
  | @update k H v ρ total ρ' _ fl hk _ old take give dep =>
    by_cases eq : l = k
    · subst l
      simp only [Function.update_self] at hh
      obtain rfl := has_unique dep hh
      rw [Hist.lastTs_add _ _ (Nat.lt_succ_self _)] at notLast
      rw [Hist.add_msg, RA.ifn notLast] at msg
      refine ⟨⟨H, ⟨hk, hpt_sub ⟨_, join_comm old⟩⟩, msg⟩, fun a _ u => ?_⟩
      have lt : t < (casVw k V H.last H.lastTs).ts k := by
        rw [casVw_ts_self]
        exact (Nat.lt_succ_of_le (Hist.le_lastTs (msg.trans_ne (Option.some_ne_none _)))).trans_le
          (le_max_right ..)
      rw [below, ite_eq_right (not_le_of_gt lt), off a u (by simp), zero_add]
      exact le_add_of_nonneg_left (below_bounds k t V (mass_nonneg a u p)).1
    · simp only [Function.update_of_ne eq] at hh
      refine ⟨⟨h, ⟨hl, hh⟩, msg⟩, fun a _ u => ?_⟩
      let U := casVw k V H.last H.lastTs
      have acq : H.lastVw ≤ U := (RA.View.le_sup_right V _).trans (RA.View.le_sup_left _ _)
      have balance : mass a u p' + mass a u fl = mass a u p + mass a u (r.part k) := by
        rw [mass_add a u dep, mass_add a u old, hpt_mass a u _ H]
        linarith [mass_add a u take, mass_add a u give]
      have le := below_le l t grow (mass_nonneg a u p) le_rfl
      have le' := below_le l t acq (mass_nonneg a u (r.part k)) le_rfl
      have b := congrArg (below l t U) balance
      rw [below_add, below_add] at b
      rw [new_at a u (Ne.symm eq) hk dep, Hist.lastVw_add _ _ _ (Nat.lt_succ_self _),
        stored_at a u (Ne.symm eq) hk, published old]
      dsimp only [U] at b le' ⊢
      linarith
  | @retire k H ρ rest Q n total _ _ H' hk old token take priv acq =>
    obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
    refine ⟨⟨h, ⟨hl, hh⟩, msg⟩, fun a _ u => ?_⟩
    have balance : mass a u p' ≤ mass a u p + mass a u (r.part k) := by
      rw [mass_add a u priv, mass_add a u old, mass_add a u take, mass_add a u token,
        hpt_mass a u H' H]
      linarith [mass_nonneg a u (acell Fml k (ACell.full Q n))]
    have b := below_le l t (V := V') le_rfl
      (add_nonneg (mass_nonneg a u p) (mass_nonneg a u (r.part k))) balance
    rw [below_add] at b
    rw [stored_at a u ne.symm hk, published old]
    linarith [below_le l t grow (mass_nonneg a u p) le_rfl,
      below_le l t acq (mass_nonneg a u (r.part k)) le_rfl]

end SSA.AtomicVisibility.Accounting.Proofs
