module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms
import Silmaril.Proofs.SSA.StageAbsorption.Partition

/-! Separating the collected thread and redistributing its peers in Neel Krishnaswami’s loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-absorption.md`. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D K : Finset 𝔸}
  {p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml}
  {σ : Cfg 𝔸 S W Fml Z} {v ρ m : Cfg 𝔸 S W Fml Y}

open SSA.V2e3b0cdc.SC.Pool (LibMg)

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] in
/-- The survivor pool with a given continuation is unique, including all table and token entries. -/
theorem read_unique (left : PRel (Cont d) NoRes σ ρ) (right : PRel (Cont d) NoRes σ v) : ρ = v :=
  Proofs.read_unique left right

variable {c : Tree (thrSigF 𝔸 Fml S).R Y}

/-- A support of the whole pool supports both the remaining children and the selected
thread with the public table. No global support law for the continuation is needed. -/
theorem supports_split (sp : Split v ρ (Cfg.one Tbl.nil t c p tk)) (hv : Supports (↑K : Set 𝔸) v) :
    Supports (↑K : Set 𝔸) ρ ∧ Supports (↑K : Set 𝔸) (Cfg.one v.toTbl t c p tk) :=
  Proofs.supports_split sp hv

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- Absorbing the survivors into the liberal observer leaves the merged configuration
literally unchanged. The new observer’s pool and token maps are disjoint unions. -/
theorem merge {U : Finset 𝔸} {Q : Type u} {a b : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml}
    (sp : Split v ρ (Cfg.one Tbl.nil t c p tk)) (empty : ρ.out = FMap.empty)
    (old : LibMg v a m) (read : BackLib id U ∅ D ρ a gE b) :
    LibMg (Cfg.one v.toTbl t c p tk) b m ∧
      Mix b.pool.pool a.pool.pool ρ.pool ∧ Mix b.pool.tok a.pool.tok ρ.tok :=
  Proofs.merge sp empty old read

end SSA.Pool.StageAbsorption
