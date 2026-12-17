module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyPreKeep.Defs
import Silmaril.Proofs.SSA.KrishnaswamiUnifForward.Thread.PoolLazyPreKeep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyPreKeep.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

/-- **A step of the pool keeps what the prefix owes**, and the state of the lazy environment, if the
part shown has no stand-in of the old threads that is not made (`hgF`).

The statement without `hgF` (the statement first asked) is **false**: the field `conf` is not kept.
The transition: a thread `t` of the pool at an action of the model, `read x` at a model of heaps
whose cells hold names (`step (read x) w = some {(w x, w)}` if `x ∈ dom w`, else `none`: equivariant,
invents no name, local), with `x` not in the part of `t` and `x ↦ a` in the heap of the part shown
`g`, where `a ∈ o.free`.  `PreStart` holds before (no field ties the heap of `g` to `o`: `tkFree` is
on the tokens of `g` only; the support of the pool `{t, x}` avoids `a`).  `Step.base` reads the whole,
`p.1 · e.1`, with `e` the product of the rest and of `g`, so the thread learns `a` and goes on as
`κ a`: every support of the pool after the step has `a`, a stand-in not made, so `conf` fails.  (The
thread faults from its own part; `Step.base` does not ask that it does not.)  With `hgF` the names
that a step learns are names of the pool, of `g`, and names made, which are new.

`hgF` holds where the part shown is the part of the liberal environment, `stripTok o.priv o.prod`
(the state after any move of the lazy environment to a state of this form): its names are those of
the old threads, of the state of `E` and of `G`, which `libConf`, `gFree` and `libProd` keep off
`o.free`. -/
theorem PreStart.step_of_free (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn : Finset 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hgF : Disjoint (supp (𝔸 := 𝔸) g.1) o.free)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).step (D, σ, Sum.inl (LzSt.start S Y g o sn)) v) :
    v.2.2 = Sum.inl (LzSt.start S Y g o sn) ∧ PreStart M sem E G Rs F v.1 v.2.1 g o sn :=
  PreStart.proof_step_of_free hW hI hP hgF h

/-- **A move of the lazy environment to a state with no thread of the rest keeps what the prefix
owes.** -/
theorem PreStart.move (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml} {o o' : LibSt 𝔸 S W Fml Y E.Q}
    {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    PreStart M sem E G Rs F v.1 v.2.1 g' o' sn' :=
  PreStart.proof_move hW hI hM hN hP h hv

/-- **After a move of the lazy environment to a state with no thread of the rest, the part shown is the
part of the liberal environment.** -/
theorem PreStart.move_part {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml}
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    g' = stripTok o'.priv o'.prod :=
  PreStart.proof_move_part h hv

/-- **Where the part shown is the part of the liberal environment, it has no stand-in that is not
made**: the hypothesis `hgF` of `PreStart.step_of_free` holds. -/
theorem PreStart.free_of_part (hN : E.Named G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hg : g = stripTok o.priv o.prod) :
    Disjoint (supp (𝔸 := 𝔸) g.1) o.free :=
  PreStart.proof_free_of_part hN hP hg

/-- A step of the pool keeps it. -/
theorem PreOut.step
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn : Finset 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hO : PreOut σ o)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).step (D, σ, Sum.inl (LzSt.start S Y g o sn)) v) :
    PreOut v.2.1 o :=
  PreOut.proof_step hP hO h

/-- A move of the lazy environment to a state with no thread of the rest keeps it. -/
theorem PreOut.move
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml} {o o' : LibSt 𝔸 S W Fml Y E.Q}
    {sn sn' : Finset 𝔸} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hP : PreStart M sem E G Rs F D σ g o sn) (hO : PreOut σ o)
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v)
    (hv : v.2.2 = Sum.inl (LzSt.start S Y g' o' sn')) :
    PreOut v.2.1 o' :=
  PreOut.proof_move hP hO h hv

end

end SSA.Vc314fd3e.SC.Pool
