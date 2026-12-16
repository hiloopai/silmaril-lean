module

public import Silmaril.SSA.Krishnaswami.Seg.BaseCodiag.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.BaseCodiag

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseCodiag.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe e u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {Y : Type v} {Z : Type w}

variable {lab : E → Z → Prop} {f : Z → Obs E ((Y ⊕ Z) ⊕ Z)}

theorem mergeBody_eq (z : Z) : mergeBody f z = map (Sum.elim (fun e => e) Sum.inr) (f z) :=
  proof_mergeBody_eq z

theorem merge_round {m : Mark} {z z' : Z} :
    (m, Sum.inr z') ∈ (mergeBody f z).ex ↔
      (m, Sum.inr z') ∈ (f z).ex ∨ (m, Sum.inl (Sum.inr z')) ∈ (f z).ex :=
  proof_merge_round

theorem merge_exit {m : Mark} {z : Z} {y : Y} :
    (m, Sum.inl y) ∈ (mergeBody f z).ex ↔ (m, Sum.inl (Sum.inl y)) ∈ (f z).ex :=
  proof_merge_exit

theorem merge_dead (z : Z) : (mergeBody f z).dead = (f z).dead :=
  proof_merge_dead z

theorem merge_inf (z : Z) : (mergeBody f z).inf ↔ (f z).inf :=
  proof_merge_inf z

/-- Inner rounds are rounds of the merged loop. -/
theorem reach_inner {m : Mark} {z z' : Z} (h : Reach f m z z') : Reach (mergeBody f) m z z' :=
  proof_reach_inner h

/-- Outer rounds are rounds of the merged loop. -/
theorem reach_outer {m : Mark} {z z' : Z} (h : Reach (dagger lab f) m z z') :
    Reach (mergeBody f) m z z' :=
  proof_reach_outer h

/-- Rounds of the merged loop are outer rounds and then inner rounds. -/
theorem reach_merge {m : Mark} {z z' : Z} (h : Reach (mergeBody f) m z z') :
    ∃ m₁ z₁ m₂, Reach (dagger lab f) m₁ z z₁ ∧ Reach f m₂ z₁ z' ∧ m = m₁ * m₂ :=
  proof_reach_merge h

/-! ## Chains without a move -/

theorem silAt_inner {d : E} {z : Z} (h : SilAt lab f d z) : SilAt lab (mergeBody f) d z :=
  proof_silAt_inner h

/-- Outer rounds for ever without a move are rounds of the merged loop for ever without a move,
if an inner round without a move keeps the dead ends of the loop state. -/
theorem silAt_outer
    (hf : ∀ z m z', (m, Sum.inr z') ∈ (f z).ex → m.moved = false → ∀ d, lab d z → lab d z')
    {d : E} {z : Z} (h : SilAt lab (dagger lab f) d z) : SilAt lab (mergeBody f) d z :=
  proof_silAt_outer hf h

/-- Rounds of the merged loop for ever without a move: infinitely many of them are outer, or from
some point all are inner. -/
theorem silAt_merge {d : E} {z : Z} (hs : SilAt lab (mergeBody f) d z) :
    SilAt lab (dagger lab f) d z ∨ ∃ m w, Reach (mergeBody f) m z w ∧ SilAt lab f d w :=
  proof_silAt_merge hs

/-! ## Chains with infinitely many marked moves -/

theorem infM_inner {z : Z} (h : InfM f z) : InfM (mergeBody f) z :=
  proof_infM_inner h

theorem infM_outer {z : Z} (h : InfM (dagger lab f) z) : InfM (mergeBody f) z :=
  proof_infM_outer h

/-- Rounds of the merged loop with infinitely many marked moves: infinitely many of the rounds are
outer, or from some point all are inner. -/
theorem infM_merge (lab : E → Z → Prop) {z : Z} (hs : InfM (mergeBody f) z) :
    InfM (dagger lab f) z ∨ ∃ m w, Reach (mergeBody f) m z w ∧ InfM f w :=
  proof_infM_merge lab hs

/-! ## The law -/

/-- Codiagonal: the loop of a loop is the merged loop.  `hf`: an inner round without a move keeps
the dead ends of the loop state. -/
theorem dagger_codiag (lab : E → Z → Prop) (f : Z → Obs E ((Y ⊕ Z) ⊕ Z))
    (hf : ∀ z m z', (m, Sum.inr z') ∈ (f z).ex → m.moved = false → ∀ d, lab d z → lab d z')
    (z : Z) : dagger lab (dagger lab f) z = dagger lab (mergeBody f) z :=
  proof_dagger_codiag lab f hf z

/-- The hypothesis of the codiagonal is needed.  Two loop states, `true` and `false`, and one dead
end, which `lab` gives to `true` only.  The inner round goes from `true` to `false` with no move,
and from `false` the body goes out to the outer loop at `true`.  The loop of loops goes round at
`true` for ever, so it has the dead end; the merged loop passes `false`, so it has not. -/
example :
    let lab : Unit → Bool → Prop := fun _ z => z = true
    let f : Bool → Obs Unit ((Empty ⊕ Bool) ⊕ Bool) := fun z =>
      if z then ⟨{(1, Sum.inr false)}, ∅, False⟩ else ⟨{(1, Sum.inl (Sum.inr true))}, ∅, False⟩
    () ∈ (dagger lab (dagger lab f) true).dead ∧ () ∉ (dagger lab (mergeBody f) true).dead := by
  intro lab f
  have hround : (1, Sum.inr true) ∈ (dagger lab f true).ex :=
    mem_dagger_ex.2 ⟨1, false, 1, Reach.single (f := f) (z := true) rfl, rfl, rfl⟩
  constructor
  · exact ⟨1, true, Reach.refl true, Or.inr ⟨fun z => z = true, rfl,
      fun z hz => ⟨hz, 1, true, hz ▸ hround, rfl, rfl⟩⟩⟩
  · rintro ⟨m, z₁, -, hd | hs⟩
    · rw [merge_dead] at hd
      cases z₁ <;> exact hd
    · obtain ⟨hl, m', z', hr, -, hs'⟩ := hs.unfold
      obtain rfl : z₁ = true := hl
      have hz' : z' = false := by
        rcases merge_round.1 hr with h | h
        · exact (Sum.inr.inj (Prod.mk.inj h).2)
        · exact absurd (Prod.mk.inj h).2 (by simp)
      rw [hz'] at hs'
      exact absurd hs'.unfold.1 (by simp [lab])

end Obs

end SSA.Seg
