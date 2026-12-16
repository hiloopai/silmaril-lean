module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Clauses.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

private theorem join_xchg {L : Type} [SepAlg L] {a f af b w : L} (h1 : Join a f af)
    (h2 : Join af b w) : ∃ ab, Join a b ab ∧ Join ab f w := by
  obtain ⟨fb, h3, h4⟩ := join_assoc h1 h2
  exact join_assoc' h4 (join_comm h3)

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

theorem proof_allocAt_mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, (∀ D' V' b p', K
      D' V' b p' → K' D' V' b p') → allocAtHolds (𝔸 := 𝔸) semR app v D V p K → allocAtHolds (𝔸 := 𝔸)
      semR app v D V p K' := by
  rintro v D V p K K' hK ⟨Q, hP, pQ, p₀, hj, h⟩
  exact ⟨Q, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
    hK _ _ _ _ ((h l hl t ht).2 p' hp')⟩⟩

theorem proof_allocAt_grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, allocAtHolds (𝔸 := 𝔸)
      semR app v D V p K → allocAtHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V'
      b p' := by
  rintro v D V p K ⟨Q, hP, pQ, p₀, hj, h⟩
  exact ⟨Q, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
    ⟨Finset.subset_insert l D, (h l hl t ht).2 p' hp'⟩⟩⟩

theorem proof_allocAt_weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, D ⊆ D₂ →
      allocAtHolds (𝔸 := 𝔸) semR app v D V p K → allocAtHolds (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b
      p' => ∃ D₁, D₁ ⊆ D' ∧ K D₁ V' b p' := by
  rintro v D D₂ V p K hD ⟨Q, hP, pQ, p₀, hj, h⟩
  refine ⟨Q, hP, pQ, p₀, hj, fun l hl t ht => ?_⟩
  have hl' : l ∉ D := fun h' => hl (hD h')
  exact ⟨(h l hl' t ht).1, fun p' hp' =>
    ⟨insert l D, Finset.insert_subset_insert l hD, (h l hl' t ht).2 p' hp'⟩⟩

theorem proof_allocAt_frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .allocAt))}, Join p f pf → allocAtHolds (𝔸 := 𝔸) semR app v D V p K → allocAtHolds (𝔸 := 𝔸)
      semR app v D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' := by
  rintro v D V p f pf K hjf ⟨Q, hP, pQ, p₀, hj, h⟩
  obtain ⟨p₀f, h1, h2⟩ := join_assoc hj hjf
  refine ⟨Q, hP, pQ, p₀f, h2, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' => ?_⟩⟩
  obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
  exact ⟨p'', h4, (h l hl t ht).2 p'' h3⟩

theorem proof_allocAt_above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, supp (𝔸 := 𝔸) V ⊆ D →
      allocAtHolds (𝔸 := 𝔸) semR app v D V p K → allocAtHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b
      p' => V ≤ V' ∧ K D' V' b p' := by
  rintro v D V p K hV ⟨Q, hP, pQ, p₀, hj, h⟩
  refine ⟨Q, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
    ⟨RA.View.le_set ?_, (h l hl t ht).2 p' hp'⟩⟩⟩
  rw [RA.View.ts_eq_zero fun h' => hl (hV h')]
  exact Nat.zero_le t

theorem proof_cas_mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .cas))}, (∀ D' V' b p', K D' V'
      b p' → K' D' V' b p') → casHolds (𝔸 := 𝔸) semR app v D V p K → casHolds (𝔸 := 𝔸) semR app v D
      V p K' := by
  rintro a D V p K K' hK ⟨c, p₀, hj, ht, hf, hw⟩
  refine ⟨c, p₀, hj, ht, fun x hx hs Vm => hK _ _ _ _ (hf x hx hs Vm),
    fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, hK _ _ _ _ h3⟩

theorem proof_cas_grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .cas))}, casHolds (𝔸 := 𝔸) semR
      app v D V p K → casHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V' b p' := by
  rintro a D V p K ⟨c, p₀, hj, ht, hf, hw⟩
  refine ⟨c, p₀, hj, ht, fun x hx hs Vm =>
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, hf x hx hs Vm⟩,
    fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, Finset.subset_union_left.trans Finset.subset_union_left, h3⟩

theorem proof_cas_weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .cas))}, D ⊆ D₂ → casHolds (𝔸
      := 𝔸) semR app v D V p K → casHolds (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b p' => ∃ D₁, D₁ ⊆ D'
      ∧ K D₁ V' b p' := by
  rintro a D D₂ V p K hD ⟨c, p₀, hj, ht, hf, hw⟩
  refine ⟨c, p₀, hj, ht, fun x hx hs Vm => ⟨_, Finset.union_subset_union_left
    (Finset.union_subset_union_left hD), hf x hx hs Vm⟩, fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, _, Finset.union_subset_union_left
    (Finset.union_subset_union_left hD), h3⟩

theorem proof_cas_frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .cas))}, Join p f pf → casHolds (𝔸 := 𝔸) semR app v D V p K → casHolds (𝔸 := 𝔸) semR app v D V
      pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' := by
  rintro a D V p f pf K hjf ⟨c, p₀, hj, ht, hf, hw⟩
  obtain ⟨p₀f, h1, h2⟩ := join_xchg hj hjf
  refine ⟨c, p₀f, h2, ht, fun x hx hs Vm => ⟨p, hjf, hf x hx hs Vm⟩,
    fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨ppQ, h3, h4⟩ := join_xchg hjf hp₁
  obtain ⟨pQ', p', h5, h6, h7⟩ := hw Vm t pQ hpQ ppQ h3
  obtain ⟨p'f, h8, h9⟩ := join_assoc h5 h4
  exact ⟨pQ', p'f, h9, h6, p', h8, h7⟩

theorem proof_cas_above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .cas))}, supp (𝔸 := 𝔸) V ⊆ D →
      casHolds (𝔸 := 𝔸) semR app v D V p K → casHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => V
      ≤ V' ∧ K D' V' b p' := by
  rintro a D V p K - ⟨c, p₀, hj, ht, hf, hw⟩
  refine ⟨c, p₀, hj, ht, fun x hx hs Vm => ⟨RA.View.le_sup_left V Vm, hf x hx hs Vm⟩,
    fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, (RA.View.le_sup_left V Vm).trans (RA.View.le_sup_left _ _), h3⟩

theorem proof_xchg_mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .xchg))}, (∀ D' V' b p', K D'
      V' b p' → K' D' V' b p') → xchgHolds (𝔸 := 𝔸) semR app v D V p K → xchgHolds (𝔸 := 𝔸) semR app
      v D V p K' := by
  rintro a D V p K K' hK ⟨c, p₀, hj, ht, hw⟩
  refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, hK _ _ _ _ h3⟩

theorem proof_xchg_grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .xchg))}, xchgHolds (𝔸 := 𝔸) semR
      app v D V p K → xchgHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V' b p' := by
  rintro a D V p K ⟨c, p₀, hj, ht, hw⟩
  refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left), h3⟩

theorem proof_xchg_weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .xchg))}, D ⊆ D₂ → xchgHolds (𝔸
      := 𝔸) semR app v D V p K → xchgHolds (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b p' => ∃ D₁, D₁ ⊆
      D' ∧ K D₁ V' b p' := by
  rintro a D D₂ V p K hD ⟨c, p₀, hj, ht, hw⟩
  refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, _, Finset.union_subset_union_left (Finset.union_subset_union_left
    (Finset.union_subset_union_left hD)), h3⟩

theorem proof_xchg_frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .xchg))}, Join p f pf → xchgHolds (𝔸 := 𝔸) semR app v D V p K → xchgHolds (𝔸 := 𝔸) semR app v
      D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' := by
  rintro a D V p f pf K hjf ⟨c, p₀, hj, ht, hw⟩
  obtain ⟨p₀f, h1, h2⟩ := join_xchg hj hjf
  refine ⟨c, p₀f, h2, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨ppQ, h3, h4⟩ := join_xchg hjf hp₁
  obtain ⟨pQ', p', h5, h6, h7⟩ := hw Vm t x pQ hpQ ppQ h3
  obtain ⟨p'f, h8, h9⟩ := join_assoc h5 h4
  exact ⟨pQ', p'f, h9, h6, p', h8, h7⟩

theorem proof_xchg_above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .xchg))}, supp (𝔸 := 𝔸) V ⊆ D →
      xchgHolds (𝔸 := 𝔸) semR app v D V p K → xchgHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' =>
      V ≤ V' ∧ K D' V' b p' := by
  rintro a D V p K - ⟨c, p₀, hj, ht, hw⟩
  refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, (RA.View.le_sup_left V Vm).trans (RA.View.le_sup_left _ _), h3⟩

theorem proof_unshare_mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .unshare))}, (∀ D' V' b p', K
      D' V' b p' → K' D' V' b p') → unshareHolds (𝔸 := 𝔸) semR app v D V p K → unshareHolds (𝔸 := 𝔸)
      semR app v D V p K' := by
  rintro l D V p K K' hK ⟨Q, t₀, p₀, hj, ht₀, h⟩
  exact ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
    hK _ _ _ _ (h Vm x pQ hpQ t ht hlt p₁ p' h1 h2)⟩

theorem proof_unshare_grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .unshare))}, unshareHolds (𝔸 := 𝔸)
      semR app v D V p K → unshareHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V'
      b p' := by
  rintro l D V p K ⟨Q, t₀, p₀, hj, ht₀, h⟩
  exact ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
    ⟨Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left),
      h Vm x pQ hpQ t ht hlt p₁ p' h1 h2⟩⟩

theorem proof_unshare_weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .unshare))}, D ⊆ D₂ →
      unshareHolds (𝔸 := 𝔸) semR app v D V p K → unshareHolds (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b
      p' => ∃ D₁, D₁ ⊆ D' ∧ K D₁ V' b p' := by
  rintro l D D₂ V p K hD ⟨Q, t₀, p₀, hj, ht₀, h⟩
  exact ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
    ⟨_, Finset.union_subset_union_left (Finset.union_subset_union_left
      (Finset.union_subset_union_left hD)), h Vm x pQ hpQ t ht hlt p₁ p' h1 h2⟩⟩

theorem proof_unshare_frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .unshare))}, Join p f pf → unshareHolds (𝔸 := 𝔸) semR app v D V p K → unshareHolds (𝔸 := 𝔸)
      semR app v D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' := by
  rintro l D V p f pf K hjf ⟨Q, t₀, p₀, hj, ht₀, h⟩
  obtain ⟨p₀f, h1, h2⟩ := join_xchg hj hjf
  refine ⟨Q, t₀, p₀f, h2, ht₀, fun Vm x pQ hpQ t ht hlt p₁' p' hp₁ hp' => ?_⟩
  obtain ⟨p₁, h3, h4⟩ := join_xchg h1 hp₁
  obtain ⟨p'', h5, h6⟩ := join_xchg h4 hp'
  exact ⟨p'', h6, h Vm x pQ hpQ t ht hlt p₁ p'' h3 h5⟩

theorem proof_unshare_above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .unshare))}, supp (𝔸 := 𝔸) V ⊆ D →
      unshareHolds (𝔸 := 𝔸) semR app v D V p K → unshareHolds (𝔸 := 𝔸) semR app v D V p fun D' V' b
      p' => V ≤ V' ∧ K D' V' b p' := by
  rintro l D V p K - ⟨Q, t₀, p₀, hj, ht₀, h⟩
  exact ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
    ⟨(RA.View.le_sup_left V Vm).trans (RA.View.le_set (Nat.le_of_lt hlt)),
      h Vm x pQ hpQ t ht hlt p₁ p' h1 h2⟩⟩

end Atomic

end RAV

end SSA
