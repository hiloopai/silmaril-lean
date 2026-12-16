module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Relabel.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Erase.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/RelabelPool.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# The RA pool along a map of signatures (notes/concurrent/ra/cas.md 5.3, (R1))

Let `f : S → S'` be a map of signatures of actions with the same results (`f.RetBij`), and `M'` a
machine with views over `S'`.  A pool over `S` and the pool over `S'` whose trees are the
relabellings of its trees have the same runs: the first on the restriction `f*M'`, the second on
`M'`.

* `PRelab f hf σ τ`: **the pool `τ` over `S'` is the pool `σ` over `S` read along `f`**: the same
  threads, modes and locks, and the tree of each thread of `τ` is `Tree.relabel₀ f hf` of its
  tree in `σ`.  `PRelab.setTree`, `addThr`, `dropThr`, `detach`, `setLock`, `dropLock`, `init`:
  the updates of a state keep it.  `joinable_iff`, `joinReady_iff`, `joinWait_iff`, `done_iff`,
  `enabled_iff`: the two pools pass the same checks.
* `PRelab.supp_le`, `PRelab.supp_eq`: the names of `τ` are names of `σ`; for an injective `f` the
  two pools have the same names.
* `PRelab.step_right`, `PRelab.step_left`: a step of the RA pool on `f*M'` from `σ` is a step on
  `M'` from `τ`, with the same new names, memory and views, to related pools; and back, for an
  injective `f`.  `PRelab.fault_iff`, `PRelab.stuck_iff`.
* `PRelab.faults_iff`, `exitsV_iff`, `exits_iff`, `diverges_iff`, `deadlocks_iff`,
  `PRelab.outR_eq`: **the two pools have the same runs and the same `out_RA`**.  They are stated
  for a machine `MR` with `M'.restrict f.withView = MR`.
* `RPoolTripleV`, `RPoolTripleTotalV`: the triples of the RA pool (`Over.PoolTripleV`,
  `RA/PoolAdequacy.lean`) for a machine with views that is not the machine of an `Over`.
  `PRelab.poolTripleV_iff`, `PRelab.poolTripleTotalV_iff`.

The laws of `Tree.relabel₀` and `Machine.restrict_step_eq_some_empty` are in
`Generic/Thread/Relabel.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

/-! ## Two pools, the second the first read along a map of signatures -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type} [Nominal 𝔸 X]

/-- **The pool `τ` over `S'` is the pool `σ` over `S` read along `f`**: the same threads, modes
and locks, and the tree of each thread of `τ` is the relabelling of its tree in `σ`. -/
structure PRelab (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij) (σ : St 𝔸 S X) (τ : St 𝔸 S' X) :
    Prop where
  threads : σ.threads = τ.threads
  tree : ∀ i t, σ.tree i = some t → τ.tree i = some (Tree.relabel₀ f hf t)
  mode : ∀ a, σ.mode a = τ.mode a
  lk : σ.lk = τ.lk

variable {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij} {σ : St 𝔸 S X} {τ : St 𝔸 S' X}

/-- The image of a tree with a finite support has one. -/
theorem hasSupp_relabel₀ {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    HasSupp (Tree.relabel₀ f hf t) :=
  Exists.elim ht fun s hs => ⟨s, Tree.relabel₀_supports hs⟩

namespace PRelab

theorem right (h : PRelab f hf σ τ) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some t) : τ.tree i = some (Tree.relabel₀ f hf t) :=
  h.tree i t ht

end PRelab

/-! ## The triples of the RA pool, for a machine with views -/

section Triple

variable [Infinite 𝔸] {Mem : Type} [NomSepAlg 𝔸 Mem]

/-- **The triple of the RA pool on `σ`, for a machine with views.**  It is `Over.PoolTripleV`
(`RA/PoolAdequacy.lean`), which is said of the machine of an `Over`: from a memory `p · g` and a
view `V` with `(V, p)` in `PR`, no run of the RA pool faults, and each exit, with the view `V'` of
the main thread at the exit, is an outcome `νB₁. (x₁, V₁, p' · g)` with `B₁` away from any finite
set given, `V ≤ V₁`, and `(x₁, V₁, p')` in `QR`. -/
def RPoolTripleV (MR : Machine 𝔸 (S.withView 𝔸) Mem) (σ : St 𝔸 S X)
    (PR : Set (RA.View 𝔸 × Mem)) (QR : Set (X × RA.View 𝔸 × Mem)) : Prop :=
  ∀ (V : RA.View 𝔸) (p g m : Mem), (V, p) ∈ PR → Join p g m →
    ¬ RPoolFaults MR (σ, Views.init V) m ∧
    ∀ B x V' m', RPoolExitsV MR (σ, Views.init V) m B x V' m' → ∀ F : Finset 𝔸,
      ∃ B₁ x₁ V₁ p' m₁, Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧
        Join p' g m₁ ∧ V ≤ V₁ ∧ (x₁, V₁, p') ∈ QR

/-- The total triple, for a machine with views: moreover no run diverges and none ends in a
deadlock.  It is `Over.PoolTripleTotalV`. -/
def RPoolTripleTotalV (MR : Machine 𝔸 (S.withView 𝔸) Mem) (σ : St 𝔸 S X)
    (PR : Set (RA.View 𝔸 × Mem)) (QR : Set (X × RA.View 𝔸 × Mem)) : Prop :=
  RPoolTripleV MR σ PR QR ∧ ∀ (V : RA.View 𝔸) (p g m : Mem), (V, p) ∈ PR → Join p g m →
    ¬ RPoolDiverges MR (σ, Views.init V) m ∧ ¬ RPoolDeadlocks9BA MR (σ, Views.init V) m

end Triple

end RAV

end SSA
