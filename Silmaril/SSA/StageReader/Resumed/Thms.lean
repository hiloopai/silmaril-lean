module

public import Silmaril.SSA.StageReader.Resumed.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms
import Silmaril.Proofs.SSA.StageReader.Resumed

/-! External transfer for Neel Krishnaswami’s resume and liberal observers.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {own : W → Finset 𝔸}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (goOn M sem E (fun _ => False) d).Q}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- Project finite reachability and retain both pool relations at the target. -/
theorem Resumed.reach (h : Resumed M sem E G d w s) (back : BackHyp M sem E (id : Y → Y) own G)
    (run : (sys M sem (goOn M sem E (fun _ => False) d)).Reach w w') :
    ∃ s', (sys M sem E).Reach s s' ∧ Resumed M sem E G d w' s' :=
  Proofs.Resumed.reach h back run

/-- A marked move projects to a single marked external move. The two
auxiliary markings are false, so neither step alternative can apply. -/
theorem Resumed.mark (h : Resumed M sem E G d w s) (back : BackHyp M sem E (id : Y → Y) own G)
    (mark : (sys M sem (goOn M sem E (fun _ => False) d)).move w true w') :
    ∃ s', (sys M sem E).move s true s' ∧ Resumed M sem E G d w' s' :=
  Proofs.Resumed.mark h back mark

/-- A resumed run with infinitely many marks gives external marked behavior. -/
theorem Resumed.inf (h : Resumed M sem E G d w s) (back : BackHyp M sem E (id : Y → Y) own G)
    (run : (sys M sem (goOn M sem E (fun _ => False) d)).Inf w) : (sys M sem E).Inf s :=
  Proofs.Resumed.inf h back run

end SSA.Pool.StageReader
