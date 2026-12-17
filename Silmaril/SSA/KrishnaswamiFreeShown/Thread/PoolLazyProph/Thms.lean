module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyProph

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyProph.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- A move of the rest layer that is no `resume` binds nothing, makes no stand-in, and forgets no name
seen. -/
theorem rest_move_keeps {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {x x' : LzSt 𝔸 S W Fml Y E.Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (h : (Env.rest M sem E G hid Rs F).move x B N l acc x')
    (hl : ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o) :
    x'.bound = x.bound ∧ x'.wait = x.wait ∧ x.seen ⊆ x'.seen :=
  proof_rest_move_keeps h hl

/-- **The prophecy, backwards over a move of the lazy environment** that is no `resume`. -/
theorem PrAt.of_move {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {q q' : (Env.lazy M sem E G hid Rs F).Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (h : (Env.lazy M sem E G hid Rs F).move q B N l acc q')
    (hl : ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o)
    (hq : ∀ c ∈ (lzOf q).bound, c.1 ∉ (lzOf q).wait ∧ c.2 ∉ (lzOf q).wait)
    (h' : PrAt bs (lzOf q')) : PrAt bs (lzOf q) :=
  PrAt.proof_of_move h hl hq h'

/-- No name of a binding made is a stand-in: kept by a move of the lazy environment that is no
`resume`.  And the stand-ins after are among those before; if the bindings made change, strictly. -/
theorem lazy_move_made {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {q q' : (Env.lazy M sem E G hid Rs F).Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (h : (Env.lazy M sem E G hid Rs F).move q B N l acc q')
    (hl : ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o)
    (hq : ∀ c ∈ (lzOf q).bound, c.1 ∉ (lzOf q).wait ∧ c.2 ∉ (lzOf q).wait) :
    (∀ c ∈ (lzOf q').bound, c.1 ∉ (lzOf q').wait ∧ c.2 ∉ (lzOf q').wait) ∧
      (lzOf q').wait ⊆ (lzOf q).wait ∧
      ((lzOf q').bound ≠ (lzOf q).bound → (lzOf q').wait ⊂ (lzOf q).wait) :=
  proof_lazy_move_made h hl hq

/-- A transition of the pool beside the lazy environment, with the ghost, from a state in which the pool
has no result: a step, which keeps the state of the environment, or a move of the environment that is
no `resume`. -/
theorem bk_tr_cases {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr v v') (hout : v.1.2.1.out = FMap.empty) :
    v'.1.2.2 = v.1.2.2 ∨ ∃ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z) (acc : Bool),
      (Env.lazyOf M sem E G Rs F).move v.1.2.2 B N l acc v'.1.2.2 ∧
      ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o :=
  proof_bk_tr_cases htr hout

/-- **The prophecy of a sequence.**  A sequence of states of the pool beside the lazy environment, with
the ghost, with a transition at every index, in which the pool has no result at any state; at the
first state no name of a binding made is a stand-in.  Then some list `bs` is the list of the bindings
of the sequence: the bindings to come are known at every state. -/
theorem prAt_of_seq
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty)
    (h0 : ∀ c ∈ (lzOf (f 0).1.2.2).bound,
      c.1 ∉ (lzOf (f 0).1.2.2).wait ∧ c.2 ∉ (lzOf (f 0).1.2.2).wait) :
    ∃ bs : List (𝔸 × 𝔸), ∀ i, PrAt bs (lzOf (f i).1.2.2) :=
  proof_prAt_of_seq htr hout h0

end

end SSA.Ve2a996fe.SC.Pool
