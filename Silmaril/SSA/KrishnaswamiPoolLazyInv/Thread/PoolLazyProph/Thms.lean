module

public import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackLem.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyProph.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyProph

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyProph.lean
   Revision 4648594c6300d96144a76f874f32d20dd76526cc. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4648594c.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace LzBd
export _root_.SSA.V35c1ddb8.SC.Pool.LzBd (made_keeps wait_ssub)
end LzBd

namespace LzSt
export _root_.SSA.V35c1ddb8.SC.Pool.LzSt
  (bind_bound bind_made bind_wait_ssub fresh_of_supp mem_bind_wait)
end LzSt

namespace PrAt
export _root_.SSA.V35c1ddb8.SC.Pool.PrAt (of_bd of_keeps of_move unbind)
end PrAt

export _root_.SSA.V35c1ddb8.SC.Pool (lazy_move_made rest_move_keeps)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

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

end SSA.V4648594c.SC.Pool
