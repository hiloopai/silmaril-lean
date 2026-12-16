module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUntil.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSync.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A tree that goes on with a continuation -/

variable {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-! ## A pool whose threads are safe, or return on the left only -/

/-- The tree returns on the left only: it is a tree with its results on the left. -/
def IsInl (a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)) : Prop :=
  ∃ x : Tree (thrSigF 𝔸 Fml S).R Y, a = Tree.bind x fun y => Tree.ret (Sum.inl y)

/-- The pool `σ₀` fits, and each of its threads returns on the left only, or is safe with its part
for the postcondition `Qr` at `ret`.  A good pool is one (`GoodQRev.goodM`).  A thread that returns on the
left only need not be safe: nothing is asked of it. -/
structure GoodM (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Qr : 𝔸 → Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)) (D : Finset 𝔸)
    (σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)) (g : Part 𝔸 W Fml) : Prop where
  /-- the pool fits the part of the environment -/
  fits : Fits sem σ₀ g
  /-- each thread returns on the left only, or is safe -/
  safe : ∀ s a p, σ₀.pool.val s = some (a, p) →
    IsInl a ∨ M.SafeDRev sem (Qr s) (σ₀.stopPost sem s) D a p

/-- The same, with less asked: a thread of the pool `σ₀` may return on the left only, with no safety
(`GoodM`), and nothing is asked of `σ` but that it is `σ₀` followed by `d`.  It fits, since `σ₀` does. -/
structure SyncM (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y) (t : 𝔸) (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml))
    (D : Finset 𝔸) (σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)) (σ σ' : Cfg 𝔸 S W Fml Y) (g : Part 𝔸 W Fml) :
    Prop where
  /-- the pool before the continuations: its threads are safe, or return on the left only -/
  shadow : GoodM M sem (syncPost t Qt) D σ₀ g
  /-- the first pool goes on with `d` -/
  left : PRel (Bnd d) InlRel σ₀ σ
  /-- the second pool goes on with `d'` -/
  right : PRel (Bnd d') InlRel σ₀ σ'

/-! ## The two pools beside an environment -/

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

/-- Two states of the two pools beside `E`: they know the same names, with the same state of `E`, and
the names of the first are known.  The id `t` is known, and while `t` is a thread it may stop with
a part of `Sp`, by its run token.  The flag says whether the thread `t` has returned on the right.
The state of the first has `J`, an invariant of its runs: it is carried to where `t` returns. -/
inductive SyncStM (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y) (t : 𝔸)
    (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop) (b : Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop
  | mk {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q} :
      SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q) → Known E D σ q → t ∈ D →
      (t ∈ σ.pool.dom → StopOk sem Sp (σ.tok.val t)) →
      (b ↔ ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) → J (D, σ, q) →
      SyncStM M sem E d d' t Qt Sp J b (D, σ, q) (D, σ', q)

end Pool

end SSA
