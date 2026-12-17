module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Defs
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyPreStart.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifCounting.Comparison

/-! Neel Krishnaswami's SC backward simulation with steps counted, conditional
on the marking and the displayed tokens at reachable states, at 710257e1. -/

public section

namespace SSA.V710257e1.SC.Pool.Comparison

universe u

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {bs : List (𝔸 × 𝔸)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- At the false marking, the two editions require the same entry facts. -/
theorem entry_at_false :
    BackStart M sem E own G Rs (fun _ => False) D σ x ↔
      V2e3b0cdc.SC.Pool.BackStart M sem E own G Rs D σ x :=
  proof_entry_at_false

/-- One liberal move supplies the earlier requirement of a finite run. -/
theorem step_at_false (hs : BackStepOk M sem E fz own G Rs (fun _ => False) bs) :
    V6807f849.SC.Pool.BackStepOk M sem E fz own G Rs bs :=
  proof_step_at_false hs

/-- At the false marking, a marked move can neither stutter nor turn into a step.
The new three cases therefore give the earlier marked-run obligation. -/
theorem move_at_false (hm : BackMoveOk M sem E fz own G Rs (fun _ => False) bs) :
    V6807f849.SC.Pool.BackMoveOk M sem E fz own G Rs bs :=
  proof_move_at_false hm

end SSA.V710257e1.SC.Pool.Comparison
