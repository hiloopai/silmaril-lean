module

public import Silmaril.SSA.StageLink.Apart.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
import Silmaril.Proofs.SSA.StageLink.Apart

/-! Preserving the ID separation proposed by Neel Krishnaswami.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {G D sn : Finset 𝔸} {g : Part 𝔸 W Fml}
  {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y E.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G R F).Q}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] in
/-- In particular, no round thread has an old result. -/
theorem Apart.preOut (a : Apart σ o) : PreOut σ o :=
  (a.mono_left Finset.subset_union_left).mono_right
    (Finset.subset_union_right.trans Finset.subset_union_left)

/-- A step keeps separation, including when an ID moves from the pool to the outbox. -/
theorem Apart.step (a : Apart σ o) (p : PreStart M sem E G R F D σ g o sn)
    (h : (sys M sem (Env.lazyOf M sem E G R F)).step (D, σ, .inl (LzSt.start S Y g o sn)) v) :
    Apart v.2.1 o :=
  Proofs.Apart.step a p h

/-- A lazy move out of a first state keeps separation from the underlying old pool,
even when the observer consumes a stand-in. This includes a collection. -/
theorem Apart.move (a : Apart σ o) (p : PreStart M sem E G R F D σ g o sn) {acc : Bool}
    (h : (sys M sem (Env.lazyOf M sem E G R F)).move (D, σ, .inl (LzSt.start S Y g o sn)) acc v) :
    Apart v.2.1 (lzOf v.2.2).env :=
  Proofs.Apart.move a p h

end SSA.Pool.StageLink
