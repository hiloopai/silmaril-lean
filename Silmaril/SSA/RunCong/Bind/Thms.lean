module

public import Silmaril.SSA.RunCong.Bind.Defs
import Silmaril.Proofs.SSA.RunCong.Bind.Sync

/-!
# Right congruence of sequencing on valid runs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15,
row 1, revision `212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
Independent proofs of his run-based congruences, 2026-12-17.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunCong.Bind

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {d d' : Z → Tree (thrSigF A F S).R Y}
  {u u' : State S E} {v v' : Shadow S E Z}

/-- Before a return, a step in the reading for `d` gives one actual step
of the composite with `d'`. The second pool can already have live threads. -/
theorem rmerge_step (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a)
    (read : Reads sem E d' u v) (nr : NoRet v.2.1) (st : (W3r M sem E d).joined.step v v') :
    ∃ u', (sys M sem E).step u u' ∧ Reads sem E d' u' v' :=
  Proofs.rmerge_step hW hM read nr st

/-- Reassemble an observer move, preserving its mark when present. -/
theorem rmerge_move (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) {b : Bool}
    (read : Reads sem E d' u v) (hm : (W3r M sem E d).joined.move v b v') :
    ∃ b' u', (sys M sem E).move u b' u' ∧ (b = true → b' = true) ∧ Reads sem E d' u' v' :=
  Proofs.rmerge_move hW hM read hm

variable [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q]
  {Mid : Finset A → Set (Z × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {t : A} {D : Finset A} {gone : Prop}

/-- The paired reading simulates internal steps, observer moves and bottom
until the principal reaches a return. -/
theorem SyncV.until (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) :
    (sys M sem E).Until (sys M sem E)
      (SyncV M sem E d d' Mid Sp t D gone) (SwV M sem E d d' Mid Sp t D gone) :=
  Proofs.sync_until hW hM

/-- Off the switch, even joint deadness transfers. The known sets may differ. -/
theorem SyncV.dead (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : SyncV M sem E d d' Mid Sp t D gone u u') (dead : (sys M sem E).Dead u) :
    (sys M sem E).Dead u' :=
  Proofs.sync_dead hW hM hE hsem h dead

end SSA.RunCong.Bind

namespace SSA.Pool

open Nom RunCong.Bind

variable {A W F Y : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {D K : Finset A} {σ τ : Cfg A S W F Y} {q : E.Q}

/-- Transfer the four observations through an until relation. At the switch
the target may know fewer names. The pool order there uses the source reservation. -/
theorem PoolLe.of_until_sub {R Sw : State S E → State S E → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (sw : ∀ u v, Sw u v → v.1 ⊆ u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2)
    (start : R (D, σ, q) (K, τ, q)) :
    (∀ ρ r, Ends M sem E D σ q ρ r → Ends M sem E K τ q ρ r) ∧
    (∀ r, Covers M sem E D σ q r → Covers M sem E K τ q r) ∧
    (∀ r, DivAt M sem E D σ q r → DivAt M sem E K τ q r) ∧
    (Infs M sem E D σ q → Infs M sem E K τ q) :=
  RunCong.Bind.Proofs.of_until_sub h hq sw start

end SSA.Pool
