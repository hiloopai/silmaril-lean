module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyProph

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyProph.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
/-- A stand-in after a binding: a name other than `u` whose image by the swap is a stand-in before. -/
theorem LzSt.mem_bind_wait {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q}
    {w u a : 𝔸} : a ∈ (x.bind w u).wait ↔ a ≠ u ∧ FinPerm.swap w u a ∈ x.wait :=
  LzSt.proof_mem_bind_wait

/-- A name that some support of the state has not is no stand-in, is not seen, and is no name of a
binding made. -/
theorem LzSt.fresh_of_supp {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {u : 𝔸}
    (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) :
    u ∉ x.wait ∧ u ∉ x.seen ∧ ∀ c ∈ x.bound, c.1 ≠ u ∧ c.2 ≠ u :=
  LzSt.proof_fresh_of_supp hu

/-- The bindings made before a binding are not renamed by it. -/
theorem LzSt.bind_bound {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {w u : 𝔸}
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀)
    (h : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait) : (x.bind w u).bound = (w, u) :: x.bound :=
  LzSt.proof_bind_bound hw hu h

/-- The stand-ins after a binding are stand-ins before it, and the stand-in bound is not one. -/
theorem LzSt.bind_wait_ssub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q}
    {w u : 𝔸} (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) :
    (x.bind w u).wait ⊂ x.wait ∧ w ∉ (x.bind w u).wait :=
  LzSt.proof_bind_wait_ssub hw hu

/-- No name of a binding made is a stand-in: kept by a binding. -/
theorem LzSt.bind_made {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {w u : 𝔸}
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀)
    (h : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait) :
    ∀ c ∈ (x.bind w u).bound, c.1 ∉ (x.bind w u).wait ∧ c.2 ∉ (x.bind w u).wait :=
  LzSt.proof_bind_made hw hu h

/-- No name of a binding made is a stand-in: kept by the bindings at a label. -/
theorem LzBd.made_keeps {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) (hx : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait) :
    ∀ c ∈ y.bound, c.1 ∉ y.wait ∧ c.2 ∉ y.wait :=
  LzBd.proof_made_keeps h hx

/-- **The prophecy, backwards over one binding.** -/
theorem PrAt.unbind {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q} {w u : 𝔸}
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀)
    (hx : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait) (h : PrAt bs (x.bind w u)) : PrAt bs x :=
  PrAt.proof_unbind hw hu hx h

/-- **The prophecy, backwards over the bindings at a label.** -/
theorem PrAt.of_bd {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) (hx : ∀ c ∈ x.bound, c.1 ∉ x.wait ∧ c.2 ∉ x.wait)
    (hy : PrAt bs y) : PrAt bs x :=
  PrAt.proof_of_bd h hx hy

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- The prophecy, backwards over a change of state that binds nothing, makes no stand-in, and forgets
no name seen. -/
theorem PrAt.of_keeps {Q : Type u} {x x' : LzSt 𝔸 S W Fml Y Q} (hb : x'.bound = x.bound)
    (hw : x'.wait = x.wait) (hs : x.seen ⊆ x'.seen) (h : PrAt bs x') : PrAt bs x :=
  PrAt.proof_of_keeps hb hw hs h

/-- The stand-ins after the bindings at a label are among those before, strictly. -/
theorem LzBd.wait_ssub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) : y.wait ⊂ x.wait :=
  LzBd.proof_wait_ssub h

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
theorem bk_tr_cases {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : (bkSys M sem (Env.lazyOf M sem E G Rs)).tr v v') (hout : v.1.2.1.out = FMap.empty) :
    v'.1.2.2 = v.1.2.2 ∨ ∃ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z) (acc : Bool),
      (Env.lazyOf M sem E G Rs).move v.1.2.2 B N l acc v'.1.2.2 ∧
      ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o :=
  proof_bk_tr_cases htr hout

/-- **The prophecy of a sequence.**  A sequence of states of the pool beside the lazy environment, with
the ghost, with a transition at every index, in which the pool has no result at any state; at the
first state no name of a binding made is a stand-in.  Then some list `bs` is the list of the bindings
of the sequence: the bindings to come are known at every state. -/
theorem prAt_of_seq
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty)
    (h0 : ∀ c ∈ (lzOf (f 0).1.2.2).bound,
      c.1 ∉ (lzOf (f 0).1.2.2).wait ∧ c.2 ∉ (lzOf (f 0).1.2.2).wait) :
    ∃ bs : List (𝔸 × 𝔸), ∀ i, PrAt bs (lzOf (f i).1.2.2) :=
  proof_prAt_of_seq htr hout h0

end SSA.V35c1ddb8.SC.Pool
