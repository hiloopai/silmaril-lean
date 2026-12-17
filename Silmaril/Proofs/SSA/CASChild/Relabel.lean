module

public import Silmaril.SSA.CASChild.Defs

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

/-! Transport the existing stale-timestamp comparison to *arbitrary*
physical pools by relabelling each thread, retaining modes and locks. -/

variable {σ : CASChild.Pool A X} {τ : CASChoice.Pool A X} {v w : Views A}
  {n m : Mem A} {G : Finset A} {z : Res A (X × Heap A)}

private def code (t : FsTree A (thrSig A (Atomic.asig A)) X) :
    FsTree A (thrSig A (Atomic.gsigW A (Atomic.Counting.IFam A))) X :=
  ⟨embed t.val, hasSupp_relabel₀ t.property⟩

private theorem exists_relabel (σ : CASChild.Pool A X) :
    ∃ τ, PRelab (incl A) ghostIncl_retBij σ τ := by
  let ts := σ.thr
  let f := fun e : FsTree A (thrSig A (Atomic.asig A)) X × ThrMode => (code e.1, e.2)
  let kids : FMap A _ := ⟨ts.dom, fun a => (ts.val a).map f, by simp [ts.hdom]⟩
  refine ⟨St.mk (code σ.main) kids σ.lk, rfl, ?_, ?_, rfl⟩
  · rintro (a | _) t ht
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp ht
      change (((σ.thr.val a).map f).map _) = _
      rw [he]
      rfl
    · cases Option.some.inj ht
      rfl
  · intro a
    change (σ.thr.val a).map _ = ((σ.thr.val a).map f).map _
    cases σ.thr.val a <;> rfl

private theorem returns_iff (h : PRelab (incl A) ghostIncl_retBij σ τ) :
    Returns (σ, v) m z ↔ CASContinuation.Returns (τ, v) m z := by
  unfold Returns CASContinuation.Returns
  simp only [h.exits_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl]

theorem returns_supp {c : Cfg A X} (h : Returns c m z) :
    supp z ⊆ supp (𝔸 := A) (c, m) := by
  obtain ⟨σ, v⟩ := c
  obtain ⟨τ, rel⟩ := exists_relabel σ
  have sub := ((returns_iff rel).mp h).support
  simpa only [supp_prod, rel.supp_eq ghostIncl_inj] using sub

theorem garbage (σ : CASChild.Pool A X) (p : CASContinuation.ViewsEq G v w)
    (e : CASContinuation.MemEq G m n) : Le (σ, v) m (σ, w) n := by
  obtain ⟨τ, rel⟩ := exists_relabel σ
  have h := CASContinuation.garbage τ p e
  refine ⟨fun z r => (returns_iff rel).mpr ((h.returns z).mp ((returns_iff rel).mp r)), ?_, ?_⟩
  · simpa only [rel.diverges_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl] using h.diverges.mp
  · simpa only [rel.deadlocks_iff ghostIncl_inj Atomic.machW_restrict_ghostIncl] using h.deadlocks.mp

end
end SSA.CASChild.Proofs
