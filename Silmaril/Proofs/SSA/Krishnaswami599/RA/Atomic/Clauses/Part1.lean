module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.Clauses.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

theorem proof_allocAt599_mono :
    ∀ {v D V p} {K K' : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, (∀ D' V' b p', K
      D' V' b p' → K' D' V' b p') → allocAtHolds599 (𝔸 := 𝔸) semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸)
      semR app v D V p K' := by
  rintro v D V p K K' hK ⟨Q, hQ, hP, pQ, p₀, hj, h⟩
  exact ⟨Q, hQ, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
    hK _ _ _ _ ((h l hl t ht).2 p' hp')⟩⟩

theorem proof_allocAt599_grow :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, allocAtHolds599 (𝔸 := 𝔸)
      semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸) semR app v D V p fun D' V' b p' => D ⊆ D' ∧ K D' V'
      b p' := by
  rintro v D V p K ⟨Q, hQ, hP, pQ, p₀, hj, h⟩
  exact ⟨Q, hQ, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
    ⟨Finset.subset_insert l D, (h l hl t ht).2 p' hp'⟩⟩⟩

theorem proof_allocAt599_weaken :
    ∀ {v D D₂ V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, D ⊆ D₂ →
      allocAtHolds599 (𝔸 := 𝔸) semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸) semR app v D₂ V p fun D' V' b
      p' => ∃ D₁, D₁ ⊆ D' ∧ K D₁ V' b p' := by
  rintro v D D₂ V p K hD ⟨Q, hQ, hP, pQ, p₀, hj, h⟩
  refine ⟨Q, hQ.trans hD, hP, pQ, p₀, hj, fun l hl t ht => ?_⟩
  have hl' : l ∉ D := fun h' => hl (hD h')
  exact ⟨(h l hl' t ht).1, fun p' hp' =>
    ⟨insert l D, Finset.insert_subset_insert l hD, (h l hl' t ht).2 p' hp'⟩⟩

theorem proof_allocAt599_frame :
    ∀ {v D V} {p f pf : Part 𝔸 (CMem 𝔸 Fam) Fml} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr
      .allocAt))}, Join p f pf → allocAtHolds599 (𝔸 := 𝔸) semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸)
      semR app v D V pf fun D' V' b pf' => ∃ p', Join p' f pf' ∧ K D' V' b p' := by
  rintro v D V p f pf K hjf ⟨Q, hQ, hP, pQ, p₀, hj, h⟩
  obtain ⟨p₀f, h1, h2⟩ := join_assoc hj hjf
  refine ⟨Q, hQ, hP, pQ, p₀f, h2, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' => ?_⟩⟩
  obtain ⟨fb, hfb, hw⟩ := join_assoc h1 hp'
  obtain ⟨p'', h3, h4⟩ := join_assoc' hw (join_comm hfb)
  exact ⟨p'', h4, (h l hl t ht).2 p'' h3⟩

theorem proof_allocAt599_above :
    ∀ {v D V p} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret (.inr .allocAt))}, supp (𝔸 := 𝔸) V ⊆ D →
      allocAtHolds599 (𝔸 := 𝔸) semR app v D V p K → allocAtHolds599 (𝔸 := 𝔸) semR app v D V p fun D' V' b
      p' => V ≤ V' ∧ K D' V' b p' := by
  rintro v D V p K hV ⟨Q, hQ, hP, pQ, p₀, hj, h⟩
  refine ⟨Q, hQ, hP, pQ, p₀, hj, fun l hl t ht => ⟨(h l hl t ht).1, fun p' hp' =>
    ⟨RA.View.le_set ?_, (h l hl t ht).2 p' hp'⟩⟩⟩
  rw [RA.View.ts_eq_zero fun h' => hl (hV h')]
  exact Nat.zero_le t

end Atomic

end RAV

end SSA
