module

public import Silmaril.SSA.StageAbsorption.Partition.Thms
public import Silmaril.SSA.StageLink.Apart.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs
import Silmaril.Proofs.SSA.StageAbsorption.Join

/-! Preserving a liberal join at an enlarged reservation in Neel Krishnaswami’s loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-absorption.md`. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {o q : LibSt 𝔸 S W Fml Y E.Q} {D₀ D G K : Finset 𝔸} {p : Part 𝔸 W Fml}
  {t : 𝔸} {tk : Option Fml} {v ρ m : Cfg 𝔸 S W Fml Y}

variable {c : Tree (thrSigF 𝔸 Fml S).R Y} {π : FinPerm 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

variable {Z : Type u} {σ : Cfg 𝔸 S W Fml Z} {r : Cfg 𝔸 S W Fml Y}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {g : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- In a resumption, each running or returned round ID is active in the combined pool.
The resuming observer may already be running other threads. -/
theorem round_ids {A : Env 𝔸 W Fml Y} {a : A.Q}
    (before : BRel sem A d (D, σ, (r, g, a)) (D₀, v, a)) :
    σ.pool.dom ∪ σ.out.dom ⊆ v.pool.dom :=
  Proofs.round_ids before

/-- Round IDs avoid the liberal observer's running, returned and private IDs.
Only the `LibJoinX` component of `LibJoinF` is needed. This holds even before
a collection and without any validity or `PreStart` premise. -/
theorem apart
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d (D, σ, (r, g, o)) (D₀, v, o))
    (old : SSA.V6807f849.SC.Pool.LibJoinX M sem E G π (D₀, v, o) s m) :
    StageLink.Apart σ o :=
  Proofs.apart before old

/-- A liberal join survives regrouping around the selected continuation. The
external state, its reservation, the permutation and the merged pool all stay
unchanged. Only the new observer needs a support at the new reservation. -/
theorem regroup {U : Finset 𝔸}
    (h : LibJoinF M sem E G π (D₀, v, o) s m) (sp : Split v ρ (Cfg.one Tbl.nil t c p tk))
    (empty : ρ.out = FMap.empty) (read : BackLib id U ∅ D ρ o (E.part o.env) q)
    (ok : LibOk E G q) (bound : Supports (↑K : Set 𝔸) q)
    (fits : Fits sem (Cfg.one v.toTbl t c p tk) ((SSA.SC.Pool.Env.liberal M sem E F).part q))
    (past : D₀ ⊆ D) (sub : D₀ ⊆ K) :
    LibJoinF M sem E G π (K, Cfg.one v.toTbl t c p tk, q) s m :=
  Proofs.regroup h sp empty read ok bound fits past sub

end SSA.Pool.StageAbsorption
