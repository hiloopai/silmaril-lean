module

import Silmaril.SSA.ConcurrentSyntax.Thms
import Silmaril.SSA.Krishnaswami.Std.MetaBeta.Thms

/-! Regression examples using the public API in Neel Krishnaswami's standard model. -/

namespace SSA.ConcurrentSyntax.Examples

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Ax : CAx (Std.thr 𝔸)}

-- Inspect both outcomes of strengthening under an ordinary binder.
example : erasable (T := Std.thr 𝔸) (Γ := []) (l := .arr .unit)
    (.new (.let_ .unit (.app .stoup (.var .z)))) = true := rfl

example : erasable (T := Std.thr 𝔸) (Γ := []) (l := .arr (.base .loc))
    (.new (.let_ .unit (.app .stoup (.var (.s .z))))) = false := rfl

example : erasable (T := Std.thr 𝔸) (Γ := [.base .tid]) (l := .arr .unit)
    (.join (.var .z) (.app .stoup .unit)) = false := rfl

-- The scheduler choice has empty footprint, irrespective of the other actions.
private theorem choice (D : CAssn (Std.thr 𝔸) []) : Preserves (Std.specs 𝔸) D Std.SEOp.ch :=
  preserves_emp _ (fun _ _ => ⟨.unit, rfl, rfl⟩) D

private def stop {Γ : Ctx Std.sig} : Reg Std.sig Γ (.arr .unit) := .app .stoup .unit

-- Two let contractions inside an effectful call. The standard model includes
-- read, write, alloc and free. None of them needs a preservation premise.
example (D : CAssn (Std.thr 𝔸) []) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (atInv (Γ := []) (Std.eff 𝔸) D
      (.op Std.SEOp.ch .unit (.let_ .unit (.let_ .unit stop))) (.op Std.SEOp.ch .unit stop)) := by
  refine lift_basic Std.eff_wkBound ?_ ?_ ?_
  · exact ⟨choice D, trivial⟩
  · exact ⟨choice D, trivial⟩
  refine .op_congr (by intro h; cases h) _ (.refl _) ?_
  refine .trans (by intro h; cases h) (.let_beta (by intro h; cases h) _ _) ?_
  exact .let_beta (by intro h; cases h) .unit stop

-- A path through a case with an unselected allocation. Its endpoints are
-- pure, and the closed invariant can be inhabited (for example emp).
example (D : CAssn (Std.thr 𝔸) []) :
    Der (Std.specs 𝔸) (Std.eff 𝔸) Ax true (atInv (Γ := []) (Std.eff 𝔸) D (.let_ .unit stop) stop) := by
  let r : Reg Std.sig [.unit] (.arr .unit) :=
    .op Std.SEOp.alloc (.pop (Std.SPOp.num 0) .unit) stop
  have hl := LEqv.case_beta_l .unit (.let_ .unit stop) r
  have hr := LEqv.case_beta_l .unit stop r
  refine lift_full Std.eff_wkBound ?_ ?_ ?_
  · exact trivial
  · exact trivial
  exact .trans (.symm hl) (.trans (.case_congr (.refl _) (.let_beta _ _) (.refl _)) hr)

end SSA.ConcurrentSyntax.Examples
