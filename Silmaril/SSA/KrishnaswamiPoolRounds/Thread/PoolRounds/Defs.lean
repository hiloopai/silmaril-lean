module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong4.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolRounds.lean
   Revision 488dd80e56e92af0a1f7b2bed52e6e11b609dd8e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

/-- **The start of a round**, as data: the names known, the table, the state of the loop, the part and
the run token of the thread, and the state of the environment that goes on (the other threads, the
part beside them, and the state of `E`). -/
structure RStart (𝔸 : Type u) [DecidableEq 𝔸] (S : ActSig.{u}) (W : Type u) [NomSepAlg 𝔸 W]
    (Fml Y A Q : Type u) where
  /-- the names known -/
  D : Finset 𝔸
  /-- the table -/
  T : Tbl 𝔸 W Fml
  /-- the state of the loop -/
  x : A
  /-- the part of the thread -/
  p : Part 𝔸 W Fml
  /-- the run token of the thread -/
  o : Option Fml
  /-- the state of the environment that goes on -/
  rest : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × Q

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

/-- **A reading of a round at a state `u` of the pool of the loop beside `E`.**  The round has the start `s`.
The state `v` is a state of the pool of the round beside the environment that goes on with the loop:
the start is a start, the pool of the one thread `c s.x` fits there, `v` is reached from it and is valid
for `Mid`, and `u` is read as `v`. -/
structure RoundAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (F : E.Q → Prop)
    (Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (s : RStart 𝔸 S W Fml Y A E.Q) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) :
    Prop where
  /-- the start of the round is a start beside the environment that goes on -/
  start : Start (E.resume M sem (Tree.go c) F) s.D s.T t s.p s.o s.rest
  /-- the names known at the start support the round -/
  sup : Supports (↑s.D : Set 𝔸) (c s.x)
  /-- the pool of the round fits at the start -/
  fits : Fits sem (Cfg.one s.T t (c s.x) s.p s.o) s.rest.2.1
  /-- the state is reached from the start -/
  reach : (sys M sem (E.resume M sem (Tree.go c) F)).Reach
    (s.D, Cfg.one s.T t (c s.x) s.p s.o, s.rest) v
  /-- the state is valid for the postcondition of a round -/
  valid : Valid M sem (E.resume M sem (Tree.go c) F) Mid Sp t v
  /-- the state of the pool of the loop is read as it -/
  rel : FRelOf sem E (Sound M sem E) (Tree.go c) u v

/-- **A state of the pool of a loop with the rounds begun.**  The names of the state are known, with those of
`D₀`; the pool is good; the thread `t` is known and, while it is in the pool, has the run token `o`; and each
entry of the list `L` is the start of a round with a reading of it at the state. -/
structure Rounds (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (F : E.Q → Prop)
    (Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (o : Option Fml) (D₀ : Finset 𝔸) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q)
    (L : List (RStart 𝔸 S W Fml Y A E.Q ×
      (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)))) :
    Prop where
  /-- the names known at first are known -/
  base : D₀ ⊆ u.1
  /-- the names of the state are known -/
  known : Known E u.1 u.2.1 u.2.2
  /-- the pool is good -/
  sound : Sound M sem E u
  /-- the thread is known -/
  tid : t ∈ u.1
  /-- the run token of the thread -/
  tok : t ∈ u.2.1.pool.dom → u.2.1.tok.val t = o
  /-- the readings of the rounds begun -/
  rounds : ∀ e ∈ L, RoundAt M sem E c F Mid Sp t e.1 u e.2

end SSA.SC.Pool
