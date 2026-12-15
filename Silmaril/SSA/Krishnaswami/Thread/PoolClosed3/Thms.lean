module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed3.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolClosed3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸]

variable [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace RunG

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run, and then a run. -/
theorem trans {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {B B' : Finset 𝔸}
    (h : RunG M sem g D σ B D₁ σ₁) (h' : RunG M sem g D₁ σ₁ B' D' σ') :
    RunG M sem g D σ (B ∪ B') D' σ' :=
  proof_trans h h'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run that makes no name, and then a step. -/
theorem snoc {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {B : Finset 𝔸}
    (h : RunG M sem g D σ ∅ D₁ σ₁) (h' : GStep M sem g D₁ σ₁ B D' σ') :
    RunG M sem g D σ B D' σ' := by
  have := h.trans (single h')
  rwa [Finset.empty_union] at this

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The names known grow. -/
theorem subset {B : Finset 𝔸} (h : RunG M sem g D σ B D' σ') : D ⊆ D' :=
  proof_subset h

end RunG

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The pool diverges if from each pool of a set it has a thread at `⊥`, or comes by one step or
more to a pool of the set. -/
theorem DivG.of_runs (I : Finset 𝔸 → Cfg 𝔸 S W Fml X → Prop) (h0 : I D σ)
    (hstep : ∀ D σ, I D σ →
      (∃ t p, σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) ∨
        ∃ D₁ σ₁ B D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧ I D' σ') :
    DivG M sem g D σ :=
  DivG.proof_of_runs I h0 hstep

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A pool that comes by a step to a pool that diverges diverges. -/
theorem DivG.step {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {B : Finset 𝔸}
    (hs : GStep M sem g D σ B D₁ σ₁) (h : DivG M sem g D₁ σ₁) : DivG M sem g D σ :=
  DivG.proof_step hs h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A pool that comes by a run to a pool that diverges diverges. -/
theorem DivG.of_run {B : Finset 𝔸} (hr : RunG M sem g D σ B D' σ')
    (h : DivG M sem g D' σ') : DivG M sem g D σ := by
  induction hr with
  | refl => exact h
  | step hs _ ih => exact (ih h).step hs

/-! ## What a step does to `Corr` -/

namespace Corr

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- Two threads of the scheduler have two ids in the pool. -/
theorem tid_inj (hc : Corr t₀ D σs σ) {i j : Thr 𝔸} (hi : i ∈ σs.threads) (hj : j ∈ σs.threads)
    (h : tid t₀ i = tid t₀ j) : i = j :=
  proof_tid_inj hc hi hj h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The id of the main thread is not a thread of the table. -/
theorem main_not_th (hc : Corr t₀ D σs σ) : σ.th.val t₀ = none :=
  proof_main_not_th hc

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of the pool is a thread of the scheduler, with the same tree. -/
theorem of_pool (hc : Corr t₀ D σs σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ∃ i ∈ σs.threads, tid t₀ i = t ∧ σs.tree i = some (Tree.forget c) :=
  proof_of_pool hc ht

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of the scheduler that has not ended is in the pool, with the same tree. -/
theorem of_tree (hc : Corr t₀ D σs σ) {i : Thr 𝔸} {tr : Tree (thrSig 𝔸 S).R X}
    (htr : σs.tree i = some tr) (hne : ¬ Ended tr) :
    ∃ c p, σ.pool.val (tid t₀ i) = some (c, p) ∧ tr = Tree.forget c :=
  proof_of_tree hc htr hne

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- More names known. -/
theorem mono (hc : Corr t₀ D σs σ) (hD : D ⊆ D') : Corr t₀ D' σs σ :=
  proof_mono hc hD

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
/-- The thread `i` takes a step: it has a new tree and a new part. -/
theorem setThr (hc : Corr t₀ D σs σ) {i : Thr 𝔸} (hi : i ∈ σs.threads)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val (tid t₀ i) = some (c, p)) (c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p' : Part 𝔸 W Fml) (hsup : Supports (↑D : Set 𝔸) c') :
    Corr t₀ D (σs.setTree i (Tree.forget c')) (σ.setThr (tid t₀ i) c' p') :=
  proof_setThr hc hi ht c' p' hsup

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
/-- A new child `a`, with an entry in the table. -/
theorem addThr (hc : Corr t₀ D σs σ) {a : 𝔸} (ha : a ∉ σs.thr.dom) (hat : a ≠ t₀)
    (haD : a ∈ D) (c₂ : Tree (thrSigF 𝔸 Fml S).R X) (pc : Part 𝔸 W Fml) (Q : Fml)
    (hsup : Supports (↑D : Set 𝔸) c₂) :
    Corr t₀ D (σs.addThr a (Tree.forget c₂))
      ((σ.setThr a c₂ pc).withTbl (σ.toTbl.thIns a (Q, .running))) :=
  proof_addThr hc ha hat haD c₂ pc Q hsup

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A child that the table has stopped is joined: it leaves the scheduler and the table. -/
theorem dropThr (hc : Corr t₀ D σs σ) {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml}
    (hth : σ.th.val a = some (Q, .stopped pq)) :
    Corr t₀ D (σs.dropThr a) (σ.withTbl (σ.toTbl.thDel a)) :=
  proof_dropThr hc hth

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A child of the table is detached: it is detached in the scheduler, and leaves the table. -/
theorem detach (hc : Corr t₀ D σs σ) {a : 𝔸} (ha : a ∈ σ.th.dom) :
    Corr t₀ D (σs.detach a) (σ.withTbl (σ.toTbl.thDel a)) :=
  proof_detach hc ha

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A lock of the table is in another state, or is new. -/
theorem setLock (hc : Corr t₀ D σs σ) {ℓ : 𝔸} (hl : ℓ ∈ D) (R : Fml)
    (e : LockE (Part 𝔸 W Fml)) :
    Corr t₀ D (σs.setLock ℓ e.st) (σ.withTbl (σ.toTbl.lkIns ℓ (R, e))) :=
  proof_setLock hc hl R e

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A lock is destroyed. -/
theorem dropLock (hc : Corr t₀ D σs σ) (ℓ : 𝔸) :
    Corr t₀ D (σs.dropLock ℓ) (σ.withTbl (σ.toTbl.lkDel ℓ)) :=
  proof_dropLock hc ℓ

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread at `stop` leaves the pool.  The scheduler does not move. -/
theorem leave (hc : Corr t₀ D σs σ) {a : 𝔸} {p : Part 𝔸 W Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) (hao : a ∉ σ.out.dom)
    {τ : Cfg 𝔸 S W Fml X} (hpool : τ.pool = σ.pool.erase a) (hout : τ.out = σ.out)
    (hlk : τ.lk = σ.lk) (hdom : τ.th.dom = σ.th.dom)
    (hrun : ∀ b Q e, τ.th.val b = some (Q, e) →
      (b ≠ a ∧ σ.th.val b = some (Q, e)) ∨ (b = a ∧ e ≠ ThrE.running)) :
    Corr t₀ D σs τ :=
  proof_leave hc ht hao hpool hout hlk hdom hrun

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The main thread returns: its result goes to the outbox.  The scheduler does not move. -/
theorem ret (hc : Corr t₀ D σs σ) {x : X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t₀ = some (Tree.ret x, p)) :
    Corr t₀ D σs ((σ.dropThr t₀).putOut t₀ x p) :=
  proof_ret hc ht

end Corr

end Pool

end SSA
