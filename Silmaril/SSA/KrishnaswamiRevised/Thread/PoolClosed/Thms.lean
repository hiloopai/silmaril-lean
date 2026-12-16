module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSafe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolClosed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

/-! ## A thread that is safe can take its step -/

section Can

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}

/-- An action of the model: each step of the machine from the whole is a step of the thread. -/
theorem can_baseRev {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B : Finset 𝔸} {b : S.Ret k} {w' : W} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p)
    (hact : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h' : W, Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) :=
  proof_can_baseRev hF ht hs hact hd

/-- `fork[P, Q]`, with an id that is new for the pool, the outbox, the table and the run tokens. -/
theorem can_forkRev {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp' : Part 𝔸 W Fml, Step M sem σ g t {a} {a}
      ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl (σ.toTbl.thIns a (Qf, .running))).setThr t
        (κ (Sum.inl a)) pp').setTok a Qf) :=
  proof_can_forkRev hF ht hs hap hao hath haz

/-- `join a`, of a thread that the table has stopped. -/
theorem can_joinRev {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .join, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp pq)
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_can_joinRev hF ht hs hth

/-- `detach a`, of a thread of the table. -/
theorem can_detachRev {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qa : Fml} {e : ThrE (Part 𝔸 W Fml)} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .detach, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, e)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_can_detachRev hF ht hs hth

/-- `newlock[R]`, with a name that is not a lock of the table. -/
theorem can_newlockRev {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p' : Part 𝔸 W Fml, Step M sem σ g t {ℓ} {ℓ}
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') :=
  proof_can_newlockRev hF ht hs hl

/-- `acquire ℓ`, of a lock that the table has free. -/
theorem can_acquireRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') :=
  proof_can_acquireRev hF ht hs hl

/-- `release ℓ`, of a lock that the table has held. -/
theorem can_releaseRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .release, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .held)) :
    ∃ r p' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') :=
  proof_can_releaseRev hF ht hs hl

/-- `destroy ℓ`, of a lock that the table has free. -/
theorem can_destroyRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') :=
  proof_can_destroyRev hF ht hs hl

end Can

end Pool

end SSA
