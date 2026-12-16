module

public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.PoolErase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolErase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

/-! ## A finite product of well-founded relations -/

/-- A family of which finitely many components may go down a relation, one at a time: it is
accessible if those components are. -/
theorem acc_update {ι α : Type*} [DecidableEq ι] (r : α → α → Prop) (s : Finset ι) :
    ∀ f : ι → α, (∀ i ∈ s, Acc r (f i)) →
      Acc (fun g f : ι → α => ∃ i ∈ s, ∃ y, r y (f i) ∧ g = Function.update f i y) f :=
  proof_acc_update r s

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem not_obAct_inr (G : S.Kind → Prop) (k : ThrKind.{0}) (v : ThrKind.Arg 𝔸 k) :
    ¬ obAct 𝔸 S G ⟨.inr k, v⟩ :=
  proof_not_obAct_inr G k v

variable {G : S.Kind → Prop}

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- The erasure of a tree that has ended has ended. -/
theorem Tree.Erases.ended {c c' : Tree (thrSig 𝔸 S).R X}
    (h : Tree.Erases (obAct 𝔸 S G) c c') (hc : Ended c) : Ended c' :=
  Tree.Erases.proof_ended h hc

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- A tree that is not at a ghost node has ended if its erasure has. -/
theorem Tree.Erases.ended_left {c c' : Tree (thrSig 𝔸 S).R X}
    (h : Tree.Erases (obAct 𝔸 S G) c c') (hn : ¬ Tree.IsOb (obAct 𝔸 S G) c) (hc : Ended c') :
    Ended c :=
  Tree.Erases.proof_ended_left h hn hc

omit [Infinite 𝔸] in
/-- The tree of a thread of a state has a finite support. -/
theorem St.hasSupp_tree {σ : St 𝔸 S X} {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (h : σ.tree i = some t) : HasSupp t :=
  St.proof_hasSupp_tree h

/-- A subtree of a node with a finite support has one. -/
theorem hasSupp_sub {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (h : HasSupp (Tree.node a κ)) (b : (thrSig 𝔸 S).R a) : HasSupp (κ b) :=
  proof_hasSupp_sub h b

namespace PErases

variable {σ τ σ' τ' : St 𝔸 S X}

omit [Infinite 𝔸] in
theorem right (h : PErases G σ τ) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some t) :
    ∃ t', τ.tree i = some t' ∧ Tree.Erases (obAct 𝔸 S G) t t' :=
  proof_right h ht

omit [Infinite 𝔸] in
theorem left (h : PErases G σ τ) {i : Thr 𝔸} {t' : Tree (thrSig 𝔸 S).R X}
    (ht' : τ.tree i = some t') :
    ∃ t, σ.tree i = some t ∧ Tree.Erases (obAct 𝔸 S G) t t' :=
  proof_left h ht'

/-! ### The updates of a state -/

omit [Infinite 𝔸] in
theorem setTree (h : PErases G σ τ) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {t t' : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) (ht' : HasSupp t')
    (he : Tree.Erases (obAct 𝔸 S G) t t') : PErases G (σ.setTree i t) (τ.setTree i t') :=
  proof_setTree h hi ht ht' he

omit [Infinite 𝔸] in
/-- A ghost step of the first pool keeps the relation. -/
theorem setTree_left (h : PErases G σ τ) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t)
    (he : ∀ t', τ.tree i = some t' → Tree.Erases (obAct 𝔸 S G) t t') :
    PErases G (σ.setTree i t) τ :=
  proof_setTree_left h hi ht he

omit [Infinite 𝔸] in
theorem addThr (h : PErases G σ τ) (a : 𝔸) {t t' : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t)
    (ht' : HasSupp t') (he : Tree.Erases (obAct 𝔸 S G) t t') :
    PErases G (σ.addThr a t) (τ.addThr a t') :=
  proof_addThr h a ht ht' he

omit [Infinite 𝔸] in
theorem dropThr (h : PErases G σ τ) (a : 𝔸) : PErases G (σ.dropThr a) (τ.dropThr a) :=
  proof_dropThr h a

omit [Infinite 𝔸] in
theorem detach (h : PErases G σ τ) {a : 𝔸} (ha : Sum.inl a ∈ σ.threads) :
    PErases G (σ.detach a) (τ.detach a) :=
  proof_detach h ha

omit [Infinite 𝔸] in
theorem setLock (h : PErases G σ τ) (ℓ : 𝔸) (s : LockSt) :
    PErases G (σ.setLock ℓ s) (τ.setLock ℓ s) :=
  proof_setLock h ℓ s

omit [Infinite 𝔸] in
theorem dropLock (h : PErases G σ τ) (ℓ : 𝔸) : PErases G (σ.dropLock ℓ) (τ.dropLock ℓ) :=
  proof_dropLock h ℓ

omit [Infinite 𝔸] in
/-- The pools of two trees, the second the erasure of the first. -/
theorem init {c c' : Tree (thrSig 𝔸 S).R X} (hc : HasSupp c) (hc' : HasSupp c')
    (h : Tree.Erases (obAct 𝔸 S G) c c') : PErases G (St.init c) (St.init c') :=
  proof_init hc hc' h

/-! ### The checks of the thread nodes -/

omit [Infinite 𝔸] in
theorem joinable_iff (h : PErases G σ τ) {a : 𝔸} : σ.Joinable a ↔ τ.Joinable a :=
  proof_joinable_iff h

omit [Infinite 𝔸] in
theorem joinReady (h : PErases G σ τ) {a : 𝔸} (hj : σ.JoinReady a) : τ.JoinReady a :=
  proof_joinReady h hj

omit [Infinite 𝔸] in
theorem joinReady_left (h : PErases G σ τ) (hset : Settled G σ τ) {a : 𝔸}
    (hj : τ.JoinReady a) : σ.JoinReady a :=
  proof_joinReady_left h hset hj

omit [Infinite 𝔸] in
/-- The erasure of a pool that is done is done. -/
theorem done_right (h : PErases G σ τ) {x : X} (hx : σ.Done x) : τ.Done x :=
  proof_done_right h hx

omit [Infinite 𝔸] in
/-- A pool with no thread at a ghost node is done if its erasure is. -/
theorem done_left (h : PErases G σ τ) (hset : Settled G σ τ) {x : X} (hx : τ.Done x) :
    σ.Done x :=
  proof_done_left h hset hx

end PErases

namespace Machine

variable {M : Machine 𝔸 S W}

variable {σ τ σ' τ' : St 𝔸 S X} {w w' : W} {B : Finset 𝔸}

theorem Quiet.trans {σ'' : St 𝔸 S X} (h : Quiet M σ w σ') (h' : Quiet M σ' w σ'') :
    Quiet M σ w σ'' :=
  Quiet.proof_trans h h'

theorem Quiet.exits {x : X} (h : Quiet M σ w σ') (hex : PoolExits M σ' w B x w') :
    PoolExits M σ w B x w' :=
  Quiet.proof_exits h hex

theorem Quiet.faults (h : Quiet M σ w σ') (hf : PoolFaults M σ' w) : PoolFaults M σ w :=
  Quiet.proof_faults h hf

theorem not_poolFaults_step (hnf : ¬ PoolFaults M σ w) (hs : PoolStep M σ w B σ' w') :
    ¬ PoolFaults M σ' w' :=
  proof_not_poolFaults_step hnf hs

end Machine

open Machine

namespace PErases

variable {M : Machine 𝔸 S W} {σ τ σ' τ' : St 𝔸 S X} {w w' : W} {B : Finset 𝔸}

/-! ### One step -/

/-- **A step of the first pool**, with names that are new for the second: a ghost step, which
keeps the relation, or the same step of the second pool. -/
theorem step_left (hG : M.Stutters G) (h : PErases G σ τ) (hs : PoolStep M σ w B σ' w')
    (hB : Disjoint B (supp τ)) :
    (ObStep G σ σ' ∧ PErases G σ' τ ∧ w' = w ∧ B = ∅) ∨
      ∃ τ', PoolStep M τ w B τ' w' ∧ PErases G σ' τ' :=
  proof_step_left hG h hs hB

/-- **A step of the second pool**, with names that are new for the first, is the same step of the
first, if no thread of the first whose erasure is not `⊥` is at a ghost node. -/
theorem step_right (h : PErases G σ τ) (hset : Settled G σ τ) (hs : PoolStep M τ w B τ' w')
    (hB : Disjoint B (supp σ)) : ∃ σ', PoolStep M σ w B σ' w' ∧ PErases G σ' τ' :=
  proof_step_right h hset hs hB

/-- A fault of the second pool is a fault of the first, if no thread of the first whose erasure
is not `⊥` is at a ghost node. -/
theorem fault_left (h : PErases G σ τ) (hset : Settled G σ τ) (hf : PoolFault M τ w) :
    PoolFault M σ w :=
  proof_fault_left h hset hf

/-! ### The ghost steps of the first pool, taken first -/

/-- A thread of the first pool takes its ghost steps: the others stay. -/
theorem settle_thread (hG : M.Stutters G) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (hfin : Tree.ObFin (obAct 𝔸 S G) t) :
    ∀ σ : St 𝔸 S X, PErases G σ τ → ¬ PoolFaults M σ w → σ.tree i = some t →
      ∃ σ', Quiet M σ w σ' ∧ PErases G σ' τ ∧ (∀ j, j ≠ i → σ'.tree j = σ.tree j) ∧
        ∃ t', σ'.tree i = some t' ∧ ¬ Tree.IsOb (obAct 𝔸 S G) t' :=
  proof_settle_thread hG hfin

/-- **The first pool takes its ghost steps**: after them no thread whose erasure is not `⊥` is at
a ghost node.  The steps end because such a thread has no infinite path of ghost nodes, and none
faults because no run of the pool does. -/
theorem settle (hG : M.Stutters G) (h : PErases G σ τ) (hnf : ¬ PoolFaults M σ w) :
    ∃ σ', Quiet M σ w σ' ∧ PErases G σ' τ ∧ Settled G σ' τ :=
  proof_settle hG h hnf

/-- **A run of the first pool that exits has the outcome of a run of the second.** -/
theorem exits_right (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ) {x : X}
    (hex : PoolExits M σ w B x w') :
    ∃ B₁ x₁ w₁, PoolExits M τ w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) :=
  proof_exits_right hE hG h hex

/-- **A run of the second pool that exits has the outcome of a run of the first**, if no run of
the first faults. -/
theorem exits_left (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ)
    (hnf : ¬ PoolFaults M σ w) {x : X} (hex : PoolExits M τ w B x w') :
    ∃ B₁ x₁ w₁, PoolExits M σ w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) :=
  proof_exits_left hE hG h hnf hex

/-! ### Faults -/

/-- **If a run of the second pool faults, a run of the first faults.** -/
theorem faults_left (hE : M.Equivariant) (hG : M.Stutters G) :
    ∀ (n : ℕ) (σ τ : St 𝔸 S X) (w : W), PErases G σ τ → PoolFaultsIn M n τ w →
      PoolFaults M σ w :=
  proof_faults_left hE hG

/-! ### Divergence -/

/-- The ghost steps from a state are well-founded, if no tree of the state has an infinite path
of ghost nodes from its root. -/
theorem _root_.SSA.acc_obStep {σ : St 𝔸 S X}
    (h : ∀ i t, σ.tree i = some t → Tree.ObFin (obAct 𝔸 S G) t) :
    Acc (fun σ' σ : St 𝔸 S X => ObStep G σ σ') σ :=
  _root_.SSA.proof_acc_obStep h

/-- **If the scheduler diverges on the first pool, the second pool diverges.** -/
theorem diverges_right (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ)
    (hd : M.withSched.Diverges (run σ) w) : PoolDiverges M τ w :=
  proof_diverges_right hE hG h hd

/-- **If the scheduler diverges on the second pool, the first pool diverges**, if no run of the
first faults.  Where a thread of the first is at a ghost node it takes that step, and the second
pool waits. -/
theorem diverges_left (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ)
    (hnf : ¬ PoolFaults M σ w) (hd : M.withSched.Diverges (run τ) w) : PoolDiverges M σ w :=
  proof_diverges_left hE hG h hnf hd

/-! ### `out` -/

/-- **The scheduler has the same `out` on a pool and on the pool with its ghost steps erased**,
if no run of the first faults; and then no run of the second faults. -/
theorem out_eq (hE : M.Equivariant) (hG : M.Stutters G) (h : PErases G σ τ)
    (hnf : ¬ M.withSched.Faults (run σ) w) :
    M.withSched.out (run σ) w = M.withSched.out (run τ) w ∧
      ¬ M.withSched.Faults (run τ) w :=
  proof_out_eq hE hG h hnf

end PErases

/-- **The scheduler has the same `out` on a tree and on its erasure**, if no run on the tree
faults; and then no run on the erasure faults. -/
theorem Machine.out_eq_of_erases {M : Machine 𝔸 S W} (hE : M.Equivariant) (hG : M.Stutters G)
    {c c' : Tree (thrSig 𝔸 S).R X} (hc : HasSupp c) (hc' : HasSupp c')
    (h : Tree.Erases (obAct 𝔸 S G) c c') {w : W}
    (hnf : ¬ M.withSched.Faults (run (St.init c)) w) :
    M.withSched.out (run (St.init c)) w = M.withSched.out (run (St.init c')) w ∧
      ¬ M.withSched.Faults (run (St.init c')) w :=
  (PErases.init hc hc' h).out_eq hE hG hnf

end SSA
