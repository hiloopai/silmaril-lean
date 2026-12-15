module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed3.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolClosed4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed4.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A step of the scheduler and a step of the pool with its parts (4.8, Proposition 4)

The configurations of the scheduler and the pools beside `g` are related by `Rel`.

* `Rel.leave`: a thread of the pool that has ended leaves it, by a step that the scheduler does not
  see: `stop`, with an entry in the table or with none, or `ret` for the main thread.
* `Rel.flush`: so if all the threads have ended the pool comes by such steps to a pool with no
  thread.
* `Rel.forward`: a step of the scheduler whose names avoid the names known is a step of the pool
  with its parts, to a related pool.  Before a `join` the child leaves the pool, if it has not.
* `Rel.backward`: a step of the pool with its parts is not seen by the scheduler, and then the pool
  has one thread less; or it is a step of the scheduler, to a related configuration.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-! ## The pool -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread at a thread node is not at an action of the model. -/
theorem not_base_node {t : 𝔸} {k₀ : ThrKind.{u}} {v₀ : (thrSigF 𝔸 Fml S).Arg (.inr k₀)}
    {κ₀ : (thrSigF 𝔸 Fml S).R ⟨.inr k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (Tree.node ⟨.inr k₀, v₀⟩ κ₀, p)) :
    ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p' : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p') :=
  proof_not_base_node ht

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread at `ret` is not at an action of the model. -/
theorem not_base_ret {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (Tree.ret x, p)) :
    ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p' : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p') :=
  proof_not_base_ret ht

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of a thread that is not at an action of the model keeps the state of the model. -/
theorem Step.whole {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hst : Step M sem σ g t B N σ')
    (hF : FitsAt sem σ g (w, τ))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w, τ') :=
  Step.proof_whole hst hF hnb

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run token of the whole after a step is one of the whole before it, or the token of a thread
that the step has made. -/
theorem Step.runs_sub {t : 𝔸} {B N : Finset 𝔸} {z z' : Part 𝔸 W Fml}
    (hst : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) (hF' : FitsAt sem σ' g z') :
    z'.2.2.2.dom ⊆ z.2.2.2.dom ∪ N :=
  Step.proof_runs_sub hst hF hF'

/-! ## More of `Corr` -/

namespace Corr

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The run tokens of the pool are not seen by the scheduler: a pool with the same table, threads
and outbox. -/
theorem of_eq (hc : Corr t₀ D σs σ) {τ : Cfg 𝔸 S W Fml X} (ht : τ.toTbl = σ.toTbl)
    (hp : τ.pool = σ.pool) (ho : τ.out = σ.out) : Corr t₀ D σs τ :=
  proof_of_eq hc ht hp ho

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- More names known. -/
theorem mono3 (hc : Corr t₀ D σs σ) (N E : Finset 𝔸) : Corr t₀ (D ∪ N ∪ E) σs σ :=
  proof_mono3 hc N E

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The threads of the pool are known. -/
theorem pool_sub (hc : Corr t₀ D σs σ) : σ.pool.dom ⊆ D :=
  proof_pool_sub hc

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The ids of the outbox are known. -/
theorem out_sub (hc : Corr t₀ D σs σ) : σ.out.dom ⊆ D :=
  proof_out_sub hc

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of the table is a child. -/
theorem th_thr (hc : Corr t₀ D σs σ) {a : 𝔸} (ha : a ∈ σ.th.dom) : a ∈ σs.thr.dom :=
  proof_th_thr hc ha

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The threads of the table are known. -/
theorem th_sub (hc : Corr t₀ D σs σ) : σ.th.dom ⊆ D :=
  proof_th_sub hc

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A name that is not known is not a lock of the table. -/
theorem lk_none (hc : Corr t₀ D σs σ) {ℓ : 𝔸} (h : ℓ ∉ D) : σ.lk.val ℓ = none :=
  proof_lk_none hc h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A lock that is free for the scheduler is free in the table. -/
theorem lk_free (hc : Corr t₀ D σs σ) {ℓ : 𝔸} (h : σs.lk.val ℓ = some LockSt.free) :
    ∃ (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) :=
  proof_lk_free hc h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A lock that is held for the scheduler is held in the table. -/
theorem lk_held (hc : Corr t₀ D σs σ) {ℓ : 𝔸} (h : σs.lk.val ℓ = some LockSt.held) :
    ∃ R : Fml, σ.lk.val ℓ = some (R, .held) :=
  proof_lk_held hc h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The names known support the state of the scheduler. -/
theorem supports (hc : Corr t₀ D σs σ) : Supports (↑D : Set 𝔸) σs :=
  proof_supports hc

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of the scheduler at a node that is not `stop` is in the pool, at the node of the same
kind. -/
theorem node (hc : Corr t₀ D σs σ) {i : Thr 𝔸} {k : (thrSig 𝔸 S).Kind}
    {v' : (thrSig 𝔸 S).Arg k} {κ : (thrSig 𝔸 S).Ret k → Tree (thrSig 𝔸 S).R X}
    (htr : σs.tree i = some (Tree.node (⟨k, v'⟩ : (thrSig 𝔸 S).Act) κ)) (hk : k ≠ .inr .stop) :
    ∃ (v : (thrSigF 𝔸 Fml S).Arg k)
      (κ' : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val (tid t₀ i) = some (Tree.node (⟨k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ', p) ∧
        thrSigF.forgetArg 𝔸 Fml S k v = v' ∧ κ = fun r => Tree.forget (κ' r) :=
  proof_node hc htr hk

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A child that the table has stopped has ended for the scheduler. -/
theorem joinReady (hc : Corr t₀ D σs σ) {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml}
    (hth : σ.th.val a = some (Q, .stopped pq)) : σs.JoinReady a :=
  proof_joinReady hc hth

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- `stop`, for a thread with an entry in the table. -/
theorem stop (hc : Corr t₀ D σs σ) {a : 𝔸} {p : Part 𝔸 W Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) (hao : a ∉ σ.out.dom)
    {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} (hth : σ.th.val a = some (Q, e))
    (pq : Part 𝔸 W Fml) :
    Corr t₀ D σs ((σ.withTbl (σ.toTbl.thIns a (Q, .stopped pq))).dropThr a) :=
  proof_stop hc ht hao hth pq

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- `stop`, for a thread with no entry in the table. -/
theorem stopRest (hc : Corr t₀ D σs σ) {a : 𝔸} {p : Part 𝔸 W Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) (hao : a ∉ σ.out.dom)
    (hth : σ.th.val a = none) (r' : Part 𝔸 W Fml) :
    Corr t₀ D σs ((σ.dropThr a).setRest r') :=
  proof_stopRest hc ht hao hth r'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
/-- `fork`: the parent goes on, and there is a new child with an entry in the table. -/
theorem fork (hc : Corr t₀ D σs σ) {i : Thr 𝔸} (hi : i ∈ σs.threads)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val (tid t₀ i) = some (c, p)) {a : 𝔸} (haD : a ∈ D) (ha : a ∉ σs.thr.dom)
    (hat : a ≠ t₀) (hap : a ∉ σ.pool.dom) (c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X)
    (pp' pc : Part 𝔸 W Fml) (Q : Fml) (h1 : Supports (↑D : Set 𝔸) c₁)
    (h2 : Supports (↑D : Set 𝔸) c₂) :
    Corr t₀ D ((σs.setTree i (Tree.forget c₁)).addThr a (Tree.forget c₂))
      (((σ.setThr a c₂ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr (tid t₀ i) c₁ pp') :=
  proof_fork hc hi ht haD ha hat hap c₁ c₂ pp' pc Q h1 h2

end Corr

/-! ## What a step does to `Rel` -/

namespace Rel

/-- A pool that is related to a configuration of the scheduler is good, for no result of a
child. -/
theorem good (hR : Rel M sem t₀ g D σs w σ) : GoodQ M sem (mainPost t₀) D σ g :=
  proof_good hR

/-- The whole of the pool is the state of the model. -/
theorem whole_eq (hR : Rel M sem t₀ g D σs w σ) {z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ τ : Tok 𝔸 Fml, z = (w, τ) :=
  proof_whole_eq hR hF

/-- The pool after a step is related to a configuration of the scheduler, if the two have the same
threads, trees and table, and the whole is the state of the model. -/
theorem of_step {t : 𝔸} {B N : Finset 𝔸} (hR : Rel M sem t₀ g D σs w σ)
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    Rel M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
  proof_of_step hR hst hd hw hc

/-- A step of the pool, as a step beside `g`, with the pool after it related. -/
theorem gstep {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : Rel M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w)) (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ Rel M sem t₀ g D' σs' w' σ' :=
  proof_gstep hR hF hst hd hdw hw hc

/-- A step of the pool that is not an action of the model, as a step beside `g`. -/
theorem gstep' {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml} (hR : Rel M sem t₀ g D σs w σ)
    (hF : FitsAt sem σ g (w, τ)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D)
    (hdw : Disjoint B (supp w))
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hc : (∀ t c p, σ'.pool.val t = some (c, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) c) →
      Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    ∃ D', GStep M sem g D σ B D' σ' ∧ Rel M sem t₀ g D' σs' w σ' :=
  proof_gstep' hR hF hst hd hdw hnb hc

/-- A thread of the pool that has ended leaves the pool, by a step that the scheduler does not
see. -/
theorem leave (hR : Rel M sem t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ Rel M sem t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t :=
  proof_leave hR ht he

/-- If all the threads have ended for the scheduler, the pool comes to a pool with no thread, by
steps that the scheduler does not see. -/
theorem flush (hR : Rel M sem t₀ g D σs w σ) (hdone : ∀ i tr, σs.tree i = some tr → Ended tr) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ Rel M sem t₀ g D' σs w σ' ∧ σ'.pool.dom = ∅ :=
  proof_flush hR hdone

/-- **Forward.**  A step of the scheduler whose names avoid the names known is a step of the pool
with its parts, to a related pool.  Before it the pool may take a step that the scheduler does
not see: at a `join`, the child leaves the pool. -/
theorem forward {B : Finset 𝔸} (hR : Rel M sem t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      Rel M sem t₀ g D' σs' w' σ' :=
  proof_forward hR hs hd

/-- A step of the pool with its parts is a step that the scheduler does not see, after which the
pool has one thread less; or it is a step of the scheduler, to a related configuration. -/
theorem backward_step {t : 𝔸} {B N : Finset 𝔸} {τ : Tok 𝔸 Fml}
    (hR : Rel M sem t₀ g D σs w σ) (hFz : FitsAt sem σ g (w, τ))
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w)) :
    (B = ∅ ∧ Rel M sem t₀ g (D ∪ N ∪ supp w) σs w σ' ∧
        σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Rel M sem t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
  proof_backward_step hR hFz hst hd

/-- **Backward.**  A step of the pool beside `g` is a step that the scheduler does not see, after
which the pool has one thread less; or it is a step of the scheduler, to a related
configuration. -/
theorem backward {B : Finset 𝔸} (hR : Rel M sem t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ Rel M sem t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Rel M sem t₀ g D' σs' w' σ' :=
  proof_backward hR h

end Rel

end Pool

end SSA
