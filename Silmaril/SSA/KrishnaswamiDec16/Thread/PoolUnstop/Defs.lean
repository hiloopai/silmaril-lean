module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSwap.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAheadSim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnstop.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A pool whose thread has stopped, and the pool before it stopped (theorems.md (L2))

In the law `fork-first` the child of the `fork` comes to `stop` while the parent is in the middle of
its tree.  When the child has stopped, the other threads go on, and each step and each move of
the pool is one of the pool in which the child has not yet stopped: the child, at `stop`, has
nothing to do with them.  So the pool after the `stop` is related to the other pool of the law
through the pool before it.

* `Cfg.stopThr τ a Q pq`: the pool `τ` after its thread `a` has stopped with the part `pq`.
* `Unst a Q ca pq ρ τ`: `ρ` is `τ` after `a` has stopped; in `τ` the thread `a` is at `ca` with `pq`, running.
* `unst_carries`: the relation is kept by what the other threads do.
* `Step.unstop`: **a step of the pool after the `stop` is a step of the pool before it**, for a
  thread that is not at a `join` or a `detach` of `a` with the handle.
* `Move.unstop`: **a move beside the pool after the `stop` is a move beside the pool before it**, if
  the part of the environment has no handle of `a` and the move does not make `a`.
* `FJThr.stopThr_ahead`: the pool that has forked, after the child has stopped and the parent has
  joined it, is the other pool.
* `FJThr.fits_stopped`: the pool that has forked fits where the pool after the `stop` does.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- An entry that is put twice. -/
theorem Tbl.thIns_thIns (T : Tbl 𝔸 W Fml) (a : 𝔸) (e e' : Fml × ThrE (Part 𝔸 W Fml)) :
    (T.thIns a e).thIns a e' = T.thIns a e' := by
  rw [← Tbl.thIns_thDel a e', Tbl.thDel_thIns_self, Tbl.thIns_thDel]

/-- The pool after its thread `a` has stopped with the part `pq`. -/
def Cfg.stopThr (τ : Cfg 𝔸 S W Fml X) (a : 𝔸) (Q : Fml) (pq : Part 𝔸 W Fml) : Cfg 𝔸 S W Fml X :=
  ((τ.withTbl (τ.toTbl.thIns a (Q, .stopped pq))).dropThr a).dropTok a

/-- The pool `ρ` is `τ` after its thread `a` has stopped: in `τ` the thread `a` is at `ca` with the part
`pq`, it is running in the table and has its run token, and it has no result. -/
def Unst (a : 𝔸) (Q : Fml) (ca : Tree (thrSigF 𝔸 Fml S).R X) (pq : Part 𝔸 W Fml)
    (ρ τ : Cfg 𝔸 S W Fml X) : Prop :=
  ρ = τ.stopThr a Q pq ∧ τ.pool.val a = some (ca, pq) ∧ τ.th.val a = some (Q, .running) ∧
    τ.tok.val a = some Q ∧ τ.out.val a = none

section Carries

variable {a : 𝔸} {Q : Fml} {ca : Tree (thrSigF 𝔸 Fml S).R X} {pq : Part 𝔸 W Fml}
  {ρ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.tbl (h : Unst a Q ca pq ρ τ) : τ.toTbl = ρ.toTbl.thSet a (some (Q, .running)) := by
  obtain ⟨rfl, -, h3, -, -⟩ := h
  show τ.toTbl = (τ.toTbl.thIns a (Q, .stopped pq)).thIns a (Q, .running)
  rw [Tbl.thIns_thIns, Tbl.thIns_self h3]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.th (h : Unst a Q ca pq ρ τ) : ρ.th.val a = some (Q, .stopped pq) := by
  obtain ⟨rfl, -⟩ := h
  exact FMap.val_insert_self _ _ _

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.no_thr (h : Unst a Q ca pq ρ τ) : ρ.pool.val a = none := by
  obtain ⟨rfl, -⟩ := h
  exact FMap.val_erase_self _ _

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.thr (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) :
    τ.pool.val s = ρ.pool.val s := by
  obtain ⟨rfl, -⟩ := h
  exact (FMap.val_erase_of_ne _ hs).symm

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.tok (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) : τ.tok.val s = ρ.tok.val s := by
  obtain ⟨rfl, -⟩ := h
  exact (FMap.val_erase_of_ne _ hs).symm

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.out (h : Unst a Q ca pq ρ τ) : τ.out = ρ.out := by
  obtain ⟨rfl, -⟩ := h
  rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.mem_pool (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) :
    s ∈ τ.pool.dom ↔ s ∈ ρ.pool.dom := by
  rw [FMap.mem_dom_iff, FMap.mem_dom_iff, h.thr hs]

end Carries

end Pool

end SSA
