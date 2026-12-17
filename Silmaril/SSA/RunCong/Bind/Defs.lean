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

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y] [Nominal A Z]
  (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F Y)
  [MulAction (FinPerm A) E.Q] (d d' : Z → Tree (thrSigF A F S).R Y)
  (Mid : Finset A → Set (Z × Part A W F)) (Sp : Finset A → Set (Part A W F))
  (t : A) (D : Finset A) (gone : Prop)

/-- The two composites have the same reading of the prefix. Its validity
is maintained beside the environment resuming with `d`. The target is
sound in both phases, by backward transport at the switch. -/
structure Paired (u u' : State S E) (v : Shadow S E Z) : Prop where
  left : Reads sem E d u v
  right : Reads sem E d' u' v
  names : v.1 = u.1
  sub : D ⊆ u.1
  valid : Valid M sem (E.resume M sem d fun _ => False) Mid Sp t v
  source : Sound M sem E u
  target : Sound M sem E u'
  known : Known E u.1 u.2.1 u.2.2
  known' : Known E u'.1 u'.2.1 u'.2.2
  id : t ∈ u'.1
  token : t ∈ u'.2.1.pool.dom → StopOk sem Sp (u'.2.1.tok.val t)
  absent : gone → t ∉ v.2.1.pool.dom

/-- Before a return of the prefix, match each transition. After the
switch, `gone` holds and no further return of the prefix is possible. -/
def SyncV (u u' : State S E) : Prop :=
  ∃ v, Paired M sem E d d' Mid Sp t D gone u u' v ∧ NoRet v.2.1

/-- The principal is at a return in the reading. The actual composites
are already at its two continuations. -/
def SwV (u u' : State S E) : Prop :=
  ∃ v, Paired M sem E d d' Mid Sp t D gone u u' v ∧
    ∃ z p, v.2.1.pool.val t = some (Tree.ret z, p)

end SSA.RunCong.Bind
