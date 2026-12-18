module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
import Silmaril.Proofs.SSA.StageReader.Labels

/-! Reading a non-collection event in Neel Krishnaswami’s lazy observer.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Ve2a996fe.SC.Pool.Env (lazy)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] [Nominal 𝔸 Z] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {G D : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {R : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {T : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

variable {l : MvLbl 𝔸 W Fml X} {l' : MvLbl 𝔸 W Fml Z} {B N : Finset 𝔸} {b : Bool}

/-- A quiet or node event is independent of the round result type and the
continuation relation. This includes moves through a middle binding state. -/
theorem event {q q' : (lazy M sem E G hid R F).Q} (h : LRel NoRes l l')
    (a : (lazy M sem E G hid R F).move q B N l b q') :
    (lazy M sem E G hid T F).move q B N l' b q' :=
  Proofs.event h a

end SSA.Pool.StageReader
