module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Steps

/-!
# Enabled transitions and the allocation index

Adapts the Silmaril `LocalPoolUniformity` argument to the designated machine.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

theorem nextParent {p pp : Share} {k b : ℤ} {i : ℕ} {v : Rank ⊕ ℤ}
    (hp : p.1 = issued k (i, v)) (hj : Join (parentPart p) (hdl World b done) pp) :
    pp.1 = writer (i + 1) := by
  rw [keepWriter hj, count, hp]
  rfl

abbrev Tester := Pool.Env ℤ World Formula Unit
noncomputable abbrev system (E : Tester) := sys machine sem E

def input : Bool → ℤ → Unit ⊕ ℤ
  | true, k => .inr k
  | false, _ => .inl ()

noncomputable def loop : Bool → ℤ → Code Unit
  | true, k => Tree.dagger linked k
  | false, _ => Tree.dagger ranked ()

theorem unfoldLoop (b : Bool) (k : ℤ) : loop b k = issue (input b k) (loop b) := by
  cases b
  · change Tree.dagger ranked () = _
    rw [Tree.dagger_fix, ranked, bindIssue]
    simp only [Tree.ret_bind, Sum.elim_inr]
    rfl
  · change Tree.dagger linked k = _
    rw [Tree.dagger_fix, linked, bindIssue]
    simp only [Tree.ret_bind, Sum.elim_inr]
    rfl

variable {E : Tester} {s u : States E} {b : Bool} {t k : ℤ} {i : ℕ}
  {v : Rank ⊕ ℤ} {p z : Share}

theorem possibleIssue (h : Active s.2.1 t (loop b k) p) (he : p.1 = writer i)
    (hf : FitsAt sem s.2.1 (E.part s.2.2) z) (hv : allowed (input b k) v) :
    ∃ (u : States E) (l : ℤ) (w : World) (pp : Share), (system E).step s u ∧ u.2.2 = s.2.2 ∧
      Active u.2.1 t (park l (loop b l)) pp ∧ pp.1 = issued l (i, v) ∧
      FitsAt sem u.2.1 (E.part u.2.2) (w, z.2) ∧ Writes z.1 l i v w := by
  obtain ⟨D, σ, q⟩ := s
  rw [unfoldLoop] at h
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ supp (𝔸 := ℤ) (input b k))
  simp only [Finset.mem_union, not_or] at hl
  obtain ⟨⟨hd, hu⟩, ha⟩ := hl
  obtain ⟨e, he', hj⟩ := frameAt hf h.here
  have hc : z.1.val.2.1.n = i + 1 := writer_of_join (he.symm ▸ rfl) hj.1
  obtain ⟨w, hg⟩ := can_write (v := v) hc hu
  have hs := issueStep h he hf hv ha hu hg
  have hh := (fitsAt_base hf h.here he' hj (issuePart he hj.1 hg) (park l (loop b l))).2
  exact ⟨_, l, w, _, .mk hf hs (Finset.disjoint_singleton_left.2 (by simp [hd, hu])), rfl,
    h.set _ _, rfl, hh, hg⟩

theorem possiblePark (h : Active s.2.1 t (park k (loop b k)) p)
    (hp : p.1 = issued k (i, v)) (hf : FitsAt sem s.2.1 (E.part s.2.2) z) :
    ∃ (u : States E) (pp z' : Share), (system E).step s u ∧ u.2.2 = s.2.2 ∧
      Active u.2.1 t (loop b k) pp ∧ pp.1 = writer (i + 1) ∧
      FitsAt sem u.2.1 (E.part u.2.2) z' ∧ z'.1 = z.1 := by
  obtain ⟨D, σ, q⟩ := s
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    ((D ∪ supp z.1) ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom ∪ p.2.1.dom)
  simp only [Finset.mem_union, not_or] at ha
  obtain ⟨⟨⟨⟨⟨⟨hd, hu⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := ha
  have hj := join_hdl_of_not_mem (z := parentPart p) done h₅
  have hs := parkStep h hp hf h₁ h₂ (FMap.not_mem_dom_iff.1 h₃) h₄ hj
  obtain ⟨_, _, z', _, _, _, _, _, _, _, _, hf', he⟩ := parkInv h hp hf hs
  exact ⟨_, _, z', .mk hf hs (Finset.disjoint_singleton_left.2 (by simp [hd, hu])), rfl,
    h.spawn _ _, nextParent hp hj, hf', he⟩

/-- The index counts allocations, including one whose fork is still pending. -/
inductive Live (b : Bool) (σ : Config Unit) (t : ℤ) : ℕ → Prop where
  | ready {k p i : _} : Active σ t (loop b k) p → p.1 = writer i → Live b σ t i
  | pending {k p i v : _} : Active σ t (park k (loop b k)) p →
      p.1 = issued k (i, v) → Live b σ t (i + 1)

theorem Live.ofPool {σ τ : Config Unit} (h : Live b σ t i) (he : τ.pool = σ.pool) : Live b τ t i := by
  cases h with
  | ready h hp => exact .ready ⟨he.symm ▸ h.here, fun a ha c p hu => h.rest a ha c p (he ▸ hu)⟩ hp
  | pending h hp => exact .pending ⟨he.symm ▸ h.here, fun a ha c p hu => h.rest a ha c p (he ▸ hu)⟩ hp

theorem Live.step (h : Live b s.2.1 t i) (hf : FitsAt sem s.2.1 (E.part s.2.2) z)
    (hs : (system E).step s u) :
    ∃ j z', Live b u.2.1 t j ∧ FitsAt sem u.2.1 (E.part u.2.2) z' ∧ u.2.2 = s.2.2 ∧
      ((j = i ∧ z'.1 = z.1) ∨
        (j = i + 1 ∧ ∃ k l v, allowed (input b k) v ∧ Writes z.1 l i v z'.1)) := by
  cases hs with
  | mk hf' hs _ =>
    obtain rfl := hf'.unique hf
    cases h with
    | ready h hp =>
      rw [unfoldLoop] at h
      obtain ⟨_, _, _, _, _, hv, hg, rfl, hf'⟩ := issueInv h hp hf hs
      exact ⟨_, _, .pending (h.set _ _) rfl, hf', rfl, .inr ⟨rfl, _, _, _, hv, hg⟩⟩
    | pending h hp =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hj, rfl, hf', he⟩ := parkInv h hp hf hs
      exact ⟨_, _, .ready (h.spawn _ _) (nextParent hp hj), hf', rfl, .inl ⟨rfl, he⟩⟩

end Proofs

end SSA.Refinement.Uniform
