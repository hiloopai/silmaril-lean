module

public import Silmaril.SSA.RunEffects.StandardExamples.Defs
import Silmaril.Proofs.SSA.RunEffects.StandardExamples

/-!
# Standard heap clients of Neel Krishnaswami's simultaneous soundness theorem

Silmaril examples (17 December 2026) using both deterministic composition
laws. See `docs/ssa/ssa-v2/comparisons/krishnaswami-sound-runs.md`.
-/

public section

namespace SSA.RunEffects.StandardExamples

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {j : CJudg (thr A) (eff A)}

/-- Both equation flags use pool equality. Typings retain moded safety and run effects. -/
theorem sc (d : Der j) : j.SemOrder (fun _ => poolEqRuns A) :=
  Proofs.sc d

/-- Extract release-acquire safety only for typings, retaining the SC interpretation of equations. -/
theorem ra (ty : j.IsTy) (d : Der j) : j.RSafe (RAV.overT A) :=
  Proofs.ra ty d

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {M : LTyR (thr A).parts Γ k}
  {t : CTm (thr A) Γ ξ l (.lab k)} {r : CTm (thr A) Γ ξ k .reg}
  {P : CAssn (thr A) Γ} {ε ε₀ : (eff A).E Γ}

/-- Unfold a loop whose recursive label is unused. The entry label may itself be effectful. -/
theorem unfoldExit (ht : Der (.lab .part L t M)) (b : Bool) :
    Der (.eqLab b L (exitLoop t) t M) :=
  Proofs.unfoldExit ht b

/-- Eliminate the loop under a label binding, for any partially typed region. -/
theorem underSlet (ht : Der (.lab .part L t M)) (hr : Der (.reg .part M r P ε)) (b : Bool) :
    Der (.eqReg b L (.slet (exitLoop t) r) (.slet t r) P) :=
  Proofs.underSlet ht hr b

/-- Use the inner equation to recover the donor's effect on the region with the loop. -/
theorem transfer (ht : Der (.lab .part L t M)) (hr : Der (.reg .part M r P ε₀))
    (donor : Der (.reg .part L (.slet t r) P ε)) :
    Der (.reg .part L (.slet (exitLoop t) r) P ε) :=
  Proofs.transfer ht hr donor

end SSA.RunEffects.StandardExamples
