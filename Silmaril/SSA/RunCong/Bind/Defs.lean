module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRCong.Thms

/-!
# Comparing two continuations of one run-valid prefix

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15,
row 1, revision `212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
Independent formalization of his paired reading, 2026-12-17.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.RunCong.Bind

open Nom Pool
open scoped ProdAlg

universe u

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}}

/-- A state of the pool executing a composite. -/
abbrev State (S : ActSig.{u}) (E : Pool.Env A W F Y) := Finset A × Cfg A S W F Y × E.Q

/-- A state in the environment that resumes the prefix. The second pool holds
the threads already executing the continuation, including any children they create. -/
abbrev Shadow (S : ActSig.{u}) (E : Pool.Env A W F Y) (Z : Type u) :=
  Finset A × Cfg A S W F Z × (Cfg A S W F Y × Part A W F × E.Q)

/-- The first pool has no pending results. Attach the continuation to its
trees, then put it beside the second pool. The shadow may know more names. -/
def Reads (sem : F → Set (Part A W F)) (E : Pool.Env A W F Y)
    (d : Z → Tree (thrSigF A F S).R Y) (u : State S E) (v : Shadow S E Z) : Prop :=
  ∃ ρ, PRel (Cont d) NoRes v.2.1 ρ ∧ JRel sem E u (v.1, ρ, v.2.2)

/-- No thread of the prefix is at a return. -/
def NoRet (σ : Cfg A S W F Z) : Prop :=
  ∀ i z r, σ.pool.val i ≠ some (Tree.ret z, r)

end SSA.RunCong.Bind
