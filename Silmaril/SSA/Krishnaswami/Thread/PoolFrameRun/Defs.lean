module

public import Silmaril.SSA.Krishnaswami.Thread.PoolUnframe.Thms
public import Mathlib.Algebra.Group.Action.Option

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFrameRun.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The frame, for runs and for the order (lab-assertions-monad.md 4.6, Lemma 1; (D10))

"The runs from `p · f` along `e` are the runs from `p` along `e` with `f` in every part of the environment,
until `t` returns, and with `f` in the part that it returns.  So `c ≤ c'` at `p` implies `c ≤ c'` at `p · f`."

* `Env.framed sem E t f`: the environment `E` with `f` in its part, until the result of `t` goes to it.  Its
  moves are the moves of `E`; the move that takes the result of `t` with the part `p · f` takes it with
  the part `p`.
* `FrRel M sem E t f`: a state of a pool beside `E`, with `f` in the part of `t` or in the part of its result,
  and the state beside `E.framed sem t f`, with `f` in the part of the environment.
* `frame_sim`, `unframe_sim`: `FrRel` is a simulation, each way.
* `frame_reach`, `unframe_reach`: **(P1), for runs.**
* `Le.frame`, `Equiv.frame`: **(P1), for the order.**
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

/-! ## Steps of the other threads -/

/-- The pool `σf` is the pool `σ` with another part for the thread `t`. -/
def RThr (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p pf : Part 𝔸 W Fml)
    (σf σ : Cfg 𝔸 S W Fml X) : Prop :=
  σf = σ.setThr t c pf ∧ σ.pool.val t = some (c, p)

/-- The pool `σf` is the pool `σ` with another part for the result of `t`. -/
def ROut (t : 𝔸) (x : X) (p pf : Part 𝔸 W Fml) (σf σ : Cfg 𝔸 S W Fml X) : Prop :=
  σf = σ.putOut t x pf ∧ σ.out.val t = some (x, p)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## The environment with a frame -/

/-- A move of the environment `E` with `f` in its part.  While it has `f` the move is a move of `E`
that does not take the result of `t`, and whose label can be done without `f`.  The move of `E` that
takes the result of `t` with the part `p · f` takes it with the part `p`: then `E` has `f` as its own. -/
inductive FrMove (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (f : Part 𝔸 W Fml) :
    E.Q × Option (Part 𝔸 W Fml) → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Bool →
      E.Q × Option (Part 𝔸 W Fml) → Prop
  | keep {q q' : E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
      {gf gf' : Part 𝔸 W Fml} :
      E.move q B N l acc q' → Join (E.part q') f gf' → (∀ y r o, l ≠ .cont t y r o) →
      MvOk sem (E.part q) l (E.part q') → FrMove sem E t f (q, some gf) B N l acc (q', some gf')
  | give {q q' : E.Q} {B N : Finset 𝔸} {acc : Bool} {x : X} {gf p pf : Part 𝔸 W Fml}
      {o : Option Fml} :
      E.move q B N (.cont t x pf o) acc q' → Join p f pf →
      FrMove sem E t f (q, some gf) B N (.cont t x p o) acc (q', none)
  | free {q q' : E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} :
      E.move q B N l acc q' → FrMove sem E t f (q, none) B N l acc (q', none)

/-- The environment `E` with `f` in its part, until the result of the thread `t` goes to it. -/
def Env.framed (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (f : Part 𝔸 W Fml) : Env 𝔸 W Fml X where
  Q := E.Q × Option (Part 𝔸 W Fml)
  part x := x.2.getD (E.part x.1)
  move := FrMove sem E t f

instance Env.framedMulAction (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (f : Part 𝔸 W Fml) :
    MulAction (FinPerm 𝔸) (E.framed sem t f).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (E.Q × Option (Part 𝔸 W Fml)))

/-- A state of a pool beside `E`, and the state beside `E` with `f`: `f` is in the part of the thread
`t`, which is safe without it, or in the part of the result of `t`, or the environment has taken
that result. -/
inductive FrRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (t : 𝔸) (f : Part 𝔸 W Fml) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml)) → Prop
  | thr {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p pf gf : Part 𝔸 W Fml} :
      σ.pool.val t = some (c, p) → Join p f pf → Join (E.part q) f gf → SafeRet M sem D c p →
      FrRel M sem E t f (D, σ.setThr t c pf, q) (D, σ, (q, some gf))
  | out {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {x : X} {p pf gf : Part 𝔸 W Fml} :
      σ.out.val t = some (x, p) → Join p f pf → Join (E.part q) f gf →
      FrRel M sem E t f (D, σ.putOut t x pf, q) (D, σ, (q, some gf))
  | done {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} :
      FrRel M sem E t f (D, σ, q) (D, σ, (q, none))

end Pool

end SSA
