module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Steps

/-! The active parent always has a successor. This works at every reachable
environment state, even if the environment never moves again. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Proofs

open Nom SepAlg Pool Pool.PoolTraces.Uniformity
open scoped ProdAlg

abbrev Tester := Pool.Env ℤ World Formula Unit
noncomputable abbrev system (m : Mode) (E : Tester) := sys (engine m) sem E

def input : Bool → ℤ → Arg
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

variable {m : Mode} {E : Tester} {s u : State E} {b : Bool} {t k : ℤ} {i : ℕ}
  {v : Rank ⊕ ℤ} {p z : Share}

theorem possibleIssue (h : Active s.2.1 t (loop b k) p) (he : p.1 = clock i)
    (hf : FitsAt sem s.2.1 (E.part s.2.2) z) (hv : allowed (input b k) v) :
    ∃ (u : State E) (l : ℤ) (w : World) (pp : Share), (system m E).step s u ∧ u.2.2 = s.2.2 ∧
      Active u.2.1 t (park l (loop b l)) pp ∧ pp.1 = issued l (i, v) ∧
      FitsAt sem u.2.1 (E.part u.2.2) (w, z.2) ∧ Growth l (i, v) z.1 w := by
  obtain ⟨D, σ, q⟩ := s
  rw [unfoldLoop] at h
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ supp (𝔸 := ℤ) (input b k))
  simp only [Finset.mem_union, not_or] at hl
  obtain ⟨⟨hd, hu⟩, ha⟩ := hl
  obtain ⟨e, _, hj⟩ := frameAt hf h.here
  have hc := he ▸ hj.1
  obtain ⟨w, hw⟩ := grow hc hu v
  have hg : Growth l (i, v) z.1 w := ⟨e.1, hc, hw⟩
  have hs := issueStep (m := m) h he hf hv ha hu hg
  exact ⟨_, l, w, _, .mk hf hs (Finset.disjoint_singleton_left.2 (by simp [hd, hu])), rfl,
    h.set _ _, rfl, fitsIssue h he hf hg, hg⟩

theorem possiblePark (h : Active s.2.1 t (park k (loop b k)) p)
    (hp : p.1 = issued k (i, v)) (hf : FitsAt sem s.2.1 (E.part s.2.2) z) :
    ∃ (u : State E) (pp z' : Share), (system m E).step s u ∧ u.2.2 = s.2.2 ∧
      Active u.2.1 t (loop b k) pp ∧ pp.1 = clock (i + 1) ∧
      FitsAt sem u.2.1 (E.part u.2.2) z' ∧ z'.1 = z.1 := by
  obtain ⟨D, σ, q⟩ := s
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    ((D ∪ supp z.1) ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom ∪ p.2.1.dom)
  simp only [Finset.mem_union, not_or] at ha
  obtain ⟨⟨⟨⟨⟨⟨hd, hu⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := ha
  have hj := join_hdl_of_not_mem (z := parentPart p) done h₅
  have hs := parkStep (m := m) h hp hf h₁ h₂ (FMap.not_mem_dom_iff.1 h₃) h₄ hj
  obtain ⟨_, _, z', _, _, _, _, _, _, _, _, hf', he⟩ := parkInv h hp hf hs
  exact ⟨_, _, z', .mk hf hs (Finset.disjoint_singleton_left.2 (by simp [hd, hu])), rfl,
    h.spawn _ _, nextParent hp hj, hf', he⟩

/-- The index counts allocations, including one whose fork is still pending. -/
inductive Live (b : Bool) (σ : Config Unit) (t : ℤ) : ℕ → Prop where
  | ready {k p i : _} : Active σ t (loop b k) p → p.1 = clock i → Live b σ t i
  | pending {k p i v : _} : Active σ t (park k (loop b k)) p →
      p.1 = issued k (i, v) → Live b σ t (i + 1)

theorem Live.ofPool {σ τ : Config Unit} (h : Live b σ t i) (he : τ.pool = σ.pool) : Live b τ t i := by
  cases h with
  | ready h hp => exact .ready ⟨he.symm ▸ h.here, fun a ha c p hu => h.rest a ha c p (he ▸ hu)⟩ hp
  | pending h hp => exact .pending ⟨he.symm ▸ h.here, fun a ha c p hu => h.rest a ha c p (he ▸ hu)⟩ hp

theorem Live.step (h : Live b s.2.1 t i) (hf : FitsAt sem s.2.1 (E.part s.2.2) z)
    (hs : (system m E).step s u) :
    ∃ j z', Live b u.2.1 t j ∧ FitsAt sem u.2.1 (E.part u.2.2) z' ∧ u.2.2 = s.2.2 ∧
      ((j = i ∧ z'.1 = z.1) ∨
        (j = i + 1 ∧ ∃ k l v, allowed (input b k) v ∧ Growth l (i, v) z.1 z'.1)) := by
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

private def Enabled (b : Bool) (t : ℤ) (s : State E) : Prop :=
  ∃ i, Live b s.2.1 t i ∧ Fits sem s.2.1 (E.part s.2.2)

private theorem enabledReach (h : Enabled b t s) (hr : (system m E).Reach s u) : Enabled b t u := by
  induction hr with
  | refl => exact h
  | tail _ hs ih =>
    obtain ⟨i, h, _, hf⟩ := ih
    rcases hs with hs | ⟨_, hm⟩
    · obtain ⟨_, _, h', hf', _⟩ := h.step hf hs
      exact ⟨_, h', _, hf'⟩
    · cases hm with
      | mk _ _ hm hF _ => exact ⟨i, h.ofPool hm.pool_eq, hF⟩

theorem divergesAtCovered {D T o q q'} (he : p.1 = clock i)
    (hf : Fits sem (Cfg.one T t (loop b k) p o) (E.part q))
    (hc : Covers (engine m) sem E D (Cfg.one T t (loop b k) p o) q q') :
    DivAt (engine m) sem E D (Cfg.one T t (loop b k) p o) q q' := by
  obtain ⟨_, _, hr⟩ := hc
  refine ⟨_, _, hr, Enabled b t, enabledReach ⟨_, .ready Active.one he, hf⟩ hr, ?_⟩
  rintro s ⟨i, h, _, hf⟩
  cases h with
  | ready h hp =>
    obtain ⟨_, _, _, _, hs, _, h', hp', hf', _⟩ := possibleIssue (m := m) h hp hf (v := .inl .leaf) trivial
    exact .inr ⟨_, hs, _, .pending h' hp', _, hf'⟩
  | pending h hp =>
    obtain ⟨_, _, _, hs, _, h', hp', hf', _⟩ := possiblePark (m := m) h hp hf
    exact .inr ⟨_, hs, _, .ready h' hp', _, hf'⟩

end SSA.LocalPoolUniformity.Proofs
