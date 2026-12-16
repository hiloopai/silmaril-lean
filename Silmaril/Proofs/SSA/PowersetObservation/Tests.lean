module

public import Silmaril.SSA.PowersetObservation.Defs

/-! # Detecting a return with restricted tests -/

public section

namespace Silmaril.SSA.PowersetObservation.Proofs

open PowersetLaws AssertionSigma
open Nat.Partrec (Code)

theorem jump_result (p : Input) : results jump p = {returned p.2} := by
  change exits {(PUnit.unit, p.2)} ∅ = _
  ext (y | e) <;> simp [exits, returned]

theorem may_jump (Q : Set Output) (p : Input) :
    p ∈ may (results jump) Q ↔ returned p.2 ∈ Q := by
  change (results jump p ∩ Q).Nonempty ↔ _
  rw [jump_result]
  simp [Set.Nonempty]

theorem may_search (n : ℕ) (Q : Set Output) (p : Input) :
    p ∈ may (results (search n)) Q ↔
      ((Denumerable.ofNat Code n).eval p.1.toNat).Dom ∧ returned p.2 ∈ Q := by
  by_cases h : ((Denumerable.ofNat Code n).eval p.1.toNat).Dom
  · have e : results (search n) p = results jump p := by
      unfold results
      rw [halts h]
      rfl
    change (results (search n) p ∩ Q).Nonempty ↔ _
    rw [e, and_iff_right h]
    exact may_jump Q p
  · have e : results (search n) p = ∅ := by
      unfold results
      rw [diverges h]
      change exits ∅ ∅ = _
      ext (y | t) <;> simp [exits]
    change (results (search n) p ∩ Q).Nonempty ↔ _
    simp [e, h]

theorem agrees_iff (B : Tests Output) (P : Set Input) (n : ℕ) :
    Agrees B P (results (search n)) (results jump) ↔
      ∀ p ∈ P, (∃ Q ∈ B, returned p.2 ∈ Q) → ((Denumerable.ofNat Code n).eval p.1.toNat).Dom := by
  constructor
  · rintro eq p hp ⟨Q, hQ, hy⟩
    have a : p ∈ P ∩ may (results jump) Q := ⟨hp, (may_jump Q p).mpr hy⟩
    rw [← eq Q hQ] at a
    exact ((may_search n Q p).mp a.2).1
  · intro dom Q hQ
    ext p
    simp only [Set.mem_inter_iff, may_search, may_jump]
    exact ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, dom p a.1 ⟨Q, hQ, a.2⟩, a.2⟩⟩

theorem equation_iff (B : Tests Output) (n : ℕ) :
    Equation B n ↔ ((∃ Q ∈ B, ∃ h, returned h ∈ Q) → Valid n) := by
  rw [Equation, agrees_iff, valid_iff]
  constructor
  · rintro d ⟨Q, hQ, h, hh⟩ i
    exact d ((i : ℤ), h) trivial ⟨Q, hQ, hh⟩
  · rintro d p - ⟨Q, hQ, hy⟩
    exact d ⟨Q, hQ, p.2, hy⟩ _

theorem observable (B : Tests Output) (n : ℕ)
    (up : ∀ Q ∈ B, returned ⁻¹' Q ∈ heapOpen integers.State) :
    Observable inputOpen B (results (search n)) ∧ Observable inputOpen B (results jump) := by
  constructor
  · intro Q hQ x h f w j a
    obtain ⟨d, b⟩ := (may_search n Q (x, h)).mp a
    exact (may_search n Q (x, w)).mpr ⟨d, up Q hQ j b⟩
  · intro Q hQ x h f w j a
    exact (may_jump Q (x, w)).mpr (up Q hQ j ((may_jump Q (x, h)).mp a))

theorem truth_only_iff (n : ℕ) :
    Observable {Set.univ} {Set.univ} (results (search n)) ↔ Valid n := by
  rw [valid_iff]
  constructor
  · intro obs i
    have e : may (results (search n)) Set.univ = Set.univ := obs _ rfl
    have t := (may_search n Set.univ ((i : ℤ), _root_.SSA.SepAlg.emp)).mp (e.symm ▸ trivial)
    exact t.1
  · rintro d Q rfl
    exact Set.eq_univ_of_forall fun p => (may_search n Set.univ p).mpr ⟨d _, trivial⟩

end Silmaril.SSA.PowersetObservation.Proofs
