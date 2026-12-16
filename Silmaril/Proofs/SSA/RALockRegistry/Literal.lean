module

public import Silmaril.SSA.RALockRegistry.Knowledge.Thms
public import Silmaril.SSA.RAModelBridge.Thms

/-! Exact names and ownership in the dynamic release/acquire table for
Neel Krishnaswami's standard pool. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockRegistry.Proofs

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : Config A X} {B : Finset A} {σ : Parts A X} {g : Part A (Heap A) (Std.Fml A)}
  {Q : A → Finset A → Set (X × Part A (Heap A) (Std.Fml A))}

/-- Lift a certified RA prefix from the specified annotated pool
beside its unchanged frame, with literally the same bound names. -/
theorem literal_run (hc : Certified root c) (hr : Run root c B d)
    (hrel : Pool.Rel (Std.model A).Mt (Std.thr A).sem root g c.known c.pool c.mem.heap σ)
    (hs : Supports (↑c.known : Set A) σ) (hg : supp g ⊆ c.known) :
    ∃ σ', Pool.RunG (Std.model A).Mt (Std.thr A).sem g c.known σ B d.known σ' ∧
      Pool.Rel (Std.model A).Mt (Std.thr A).sem root g d.known d.pool d.mem.heap σ' ∧
      Supports (↑d.known : Set A) σ' := by
  induction hr generalizing σ with
  | refl => exact ⟨σ, .refl _ _, hrel, hs⟩
  | step h _ ih =>
    have step := move_project hc.1 (certified_current hc) h.1
    obtain ⟨_, _, D', σ₁, ha, hb, h₁⟩ := hrel.forward step h.2.1
    have lift := ha.snoc hb
    obtain ⟨he, hs₁⟩ := pool_names Std.mt_noInvent Heap.w1 lift hs hg
    rw [← h.2.2] at he
    subst D'
    obtain ⟨σ', ht, h₂, hs'⟩ := ih (step_certified hc h) h₁ hs₁ (hg.trans lift.subset)
    exact ⟨σ', lift.trans ht, h₂, hs'⟩

/-- Flush the scheduler's ended threads in the annotated pool.
The actual return and its full part satisfy the knowledge-dependent post. -/
theorem literal_exit (hc : Certified root c) {x : X} (he : Exits root c B x d)
    (hrel : Pool.Rel (Std.model A).Mt (Std.thr A).sem root g c.known c.pool c.mem.heap σ)
    (hs : Supports (↑c.known : Set A) σ) (hg : supp g ⊆ c.known)
    (hQ : ∀ t, Monotone (Q t)) (hG : Pool.GoodQ (Std.model A).Mt (Std.thr A).sem Q c.known σ g)
    (ho : ∀ a u, σ.out.val a = some u → u ∈ Q a c.known) :
    ∃ σ' p, Pool.RunG (Std.model A).Mt (Std.thr A).sem g c.known σ B d.known σ' ∧
      Pool.Rel (Std.model A).Mt (Std.thr A).sem root g d.known d.pool d.mem.heap σ' ∧
      σ'.pool.dom = ∅ ∧ σ'.out.val root = some (x, p) ∧ (x, p) ∈ Q root d.known := by
  obtain ⟨σ₁, hrun, h₁, hs₁⟩ := literal_run hc he.1 hrel hs hg
  obtain ⟨D', σ', hf, h₂, h0⟩ := h₁.flush (St.done_iff.mp he.2).2
  have hD := (pool_names Std.mt_noInvent Heap.w1 hf hs₁ (hg.trans hrun.subset)).1
  rw [Finset.union_empty] at hD
  subst D'
  obtain ⟨p, hp⟩ := h₂.corr.out_of_done he.2 h0
  have ht := hrun.trans hf
  rw [Finset.union_empty] at ht
  exact ⟨σ', p, ht, h₂, h0, hp, (pool_posts hQ ht hG ho).2 _ _ hp⟩

end SSA.RALockRegistry.Proofs
