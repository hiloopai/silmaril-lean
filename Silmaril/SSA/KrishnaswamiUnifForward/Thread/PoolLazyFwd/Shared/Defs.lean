module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyPreStart.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwd.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- **The pool of the round at the two types.**  The pool `σ` has the threads of `σr` with their
results read by `τz`, the results of `σr` read by `τz`, its run tokens and its rest slot.  Nothing is
said of the tables. -/
structure RoundPool (τz : Zr → Z) (σr : Cfg 𝔸 S W Fml Zr) (σ : Cfg 𝔸 S W Fml Z) : Prop where
  /-- the threads -/
  pool : ∀ t, σ.pool.val t =
    (σr.pool.val t).map fun e => (Tree.bind e.1 fun z => Tree.ret (τz z), e.2)
  /-- the results -/
  out : ∀ t, σ.out.val t = (σr.out.val t).map fun e => (τz e.1, e.2)
  /-- the run tokens -/
  tok : σ.tok = σr.tok
  /-- the rest slot -/
  rest : σ.rest = σr.rest

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- The environment of the real run: the liberal environment of `E`, which takes the results of the
round and goes on with `d`. -/
abbrev Env.goOn (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    SSA.Pool.Env 𝔸 W Fml Zr :=
  (SSA.SC.Pool.Env.liberal M sem E F).resume M sem d fun x => F x.env

instance Env.goOnMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) : MulAction (FinPerm 𝔸) (Env.goOn M sem E F d).Q :=
  Env.resumeMulAction M sem (SSA.SC.Pool.Env.liberal M sem E F) d fun x => F x.env

/-- **A transition leaves the real table as it is at the private copies** ((S4), at one transition).
`σr` and `σr'` are the real pool before and after. -/
def CopyKept {Q : Type u} (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (x : LzSt 𝔸 S W Fml Y Q)
    (σr σr' : Cfg 𝔸 S W Fml Zr) : Prop :=
  (∀ ℓ ∈ x.pool.lk.dom \ x.priv,
    (θ • σr').lk.val (bdPerm pre ℓ) = (θ • σr).lk.val (bdPerm pre ℓ)) ∧
  ∀ a ∈ x.pool.th.dom \ x.priv,
    (θ • σr').th.val (bdPerm pre a) = (θ • σr).th.val (bdPerm pre a)

/-- **The hypotheses of (S3)**: those of the way back; the moves of `E` say that they come to know
only the names that they make (`E` is tight); the marking, the reading of the results, the tree that
goes on and the results that are good are kept by the permutations that fix the names had for good;
and a good result may go on, in the lazy environment, as the real tree with any renaming of the
names that the result does not show. -/
structure FwdHyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    Prop where
  /-- the hypotheses of the way back -/
  back : BackHyp M sem E fz own G
  /-- `E` is tight -/
  tight : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
    E.move q B N l acc q' → N = B
  /-- the marking -/
  fEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)
  /-- the reading of the results -/
  tEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, τz (π • z) = π • τz z
  /-- the tree that goes on -/
  dEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, d (π • z) = π • d z
  /-- the results that are good -/
  jEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z p, Jr z p → Jr (π • z) (π • p)
  /-- a good result goes on as the real tree, with the names that it does not show renamed -/
  res : ∀ (z : Zr) (p : Part 𝔸 W Fml) (π : FinPerm 𝔸), Jr z p →
    (∀ a ∈ G ∪ supp (𝔸 := 𝔸) (τz z) ∪ supp (𝔸 := 𝔸) p, π a = a) → Rs (τz z) p (π • d z)

end

end SSA.Vc314fd3e.SC.Pool
