module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolClosed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A thread of a good pool can take its step (lab-assertions-monad.md 4.8, Proposition 4)

For a closed program the pool with its parts is compared with the scheduler.  This file has what
is needed of the pool with its parts alone.

* `FMap.insert_comm`: two cells at two names, in either order.
* `fitsAt_base`: the whole after an action of the model.
* `can_base`, `can_fork`, `can_stop`, `can_stopRest`, `can_join`, `can_detach`, `can_newlock`, `can_acquire`,
  `can_release`, `can_destroy`: a thread that is safe with its part, in a pool that fits, takes the step
  of its node, if the table allows it: the parts that the step asks for are there.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The fit, with the whole -/

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The whole after an action of the model: the state that the action gives, and the tokens as
they were.  The whole before is the product of the part of the thread and of all the rest. -/
theorem fitsAt_base {σ : Cfg 𝔸 S W Fml X} {g z z₀ p e : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {h' w' : W} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e)
    (hpe : Join p e z₀) (hj' : Join h' e.1 w') (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    z₀ = z ∧ FitsAt sem (σ.setThr t c' (h', p.2)) g (w', z.2) :=
  proof_fitsAt_base hF ht he hpe hj' c'

/-! ## A thread that is safe can take its step -/

section Can

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}

/-- An action of the model: each step of the machine from the whole is a step of the thread. -/
theorem can_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B : Finset 𝔸} {b : S.Ret k} {w' : W} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p)
    (hact : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h' : W, Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) :=
  proof_can_base hF ht hs hact hd

/-- `fork[P, Q]`, with an id that is new for the pool, the outbox, the table and the run tokens. -/
theorem can_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp' : Part 𝔸 W Fml, Step M sem σ g t {a} {a}
      ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl (σ.toTbl.thIns a (Qf, .running))).setThr t
        (κ (Sum.inl a)) pp').setTok a Qf) :=
  proof_can_fork hF ht hs hap hao hath haz

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `stop`, for a thread with its run token that the table has running. -/
theorem can_stop {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qf : Fml}
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : σ.tok.val t = some Qf) (hth : σ.th.val t = some (Qf, .running)) (hp : p ∈ sem Qf) :
    Step M sem σ g t ∅ ∅
      (((σ.withTbl (σ.toTbl.thIns t (Qf, .stopped p))).dropThr t).dropTok t) :=
  Step.stop ht htok hth hp

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `stop`, for a thread with its run token and with no entry in the table. -/
theorem can_stopRest
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qf : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : σ.tok.val t = some Qf) (hp : p ∈ sem Qf) (hth : σ.th.val t = none) :
    ∃ r' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅ (((σ.dropThr t).setRest r').dropTok t) :=
  proof_can_stopRest hF ht htok hp hth

/-- `join a`, of a thread that the table has stopped. -/
theorem can_join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .join, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp pq)
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_can_join hF ht hs hth

/-- `detach a`, of a thread of the table. -/
theorem can_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qa : Fml} {e : ThrE (Part 𝔸 W Fml)} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .detach, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, e)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_can_detach hF ht hs hth

/-- `newlock[R]`, with a name that is not a lock of the table. -/
theorem can_newlock {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p' : Part 𝔸 W Fml, Step M sem σ g t {ℓ} {ℓ}
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') :=
  proof_can_newlock hF ht hs hl

/-- `acquire ℓ`, of a lock that the table has free. -/
theorem can_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') :=
  proof_can_acquire hF ht hs hl

/-- `release ℓ`, of a lock that the table has held. -/
theorem can_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .release, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .held)) :
    ∃ r p' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') :=
  proof_can_release hF ht hs hl

/-- `destroy ℓ`, of a lock that the table has free. -/
theorem can_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : M.SafeD sem Q Sp D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') :=
  proof_can_destroy hF ht hs hl

end Can

end Pool

end SSA
