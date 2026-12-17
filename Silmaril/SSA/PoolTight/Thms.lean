module

public import Silmaril.SSA.PoolTight.Defs
import Silmaril.Proofs.SSA.PoolTight.Projection
import Silmaril.Proofs.SSA.PoolTight.Restore

/-! Independent proofs of Neel Krishnaswami’s two tight-observer claims.
Tightening preserves the existence of infinitely many marked moves from a known start.
See `Silmaril/SSA/PoolTight/README.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

universe u
namespace SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u}

variable [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {E : Env A W F X} {G : Finset A} {sem : F → Set (Part A W F)} {M : Machine A S W}

/-- Tightening preserves the fixed names and all naming obligations. -/
theorem Env.Named.tightened [MulAction (FinPerm A) E.Q] (h : E.Named G) : E.tightened.Named G :=
  Tight.Proofs.named h

/-- The pool and observer keep the same supports. -/
theorem Known.tightened [MulAction (FinPerm A) E.Q] {σ : Cfg A S W F X} {q : E.Q}
    (h : Known E G σ q) : Known E.tightened G σ q :=
  ⟨h.env.tightened, h.pool, h.state⟩

namespace Tight

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] in
/-- Project each transition onto the same pool and observer. It suffices
that the original observer learns the names it makes. -/
theorem project (learn : ∀ q B N l b q', E.move q B N l b q' → B ⊆ N) :
    Sys.Sim (sys M sem E) (sys M sem E.tightened) (Projects (E := E)) :=
  Proofs.project learn

variable [MulAction (FinPerm A) E.Q]

/-- Restore the original observer, extending the renaming as the run proceeds. -/
theorem restore (env : E.Named G) (equiv : M.Equivariant)
    (sat : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (w1 : NomSepAlg.W1 A W) :
    Sys.Sim (sys M sem E.tightened) (sys M sem E) (Related (E := E) G) :=
  Proofs.restore env equiv sat w1

/-- From the very same known state, the original observer admits infinitely
many marks exactly when the tight observer does. Later names can differ. -/
theorem infs_iff (equiv : M.Equivariant)
    (sat : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (w1 : NomSepAlg.W1 A W) {σ : Cfg A S W F X} {q : E.Q} (h : Known E G σ q) :
    Infs M sem E.tightened G σ q ↔ Infs M sem E G σ q :=
  Proofs.infs_iff equiv sat w1 h

end Tight
end SSA.Pool
