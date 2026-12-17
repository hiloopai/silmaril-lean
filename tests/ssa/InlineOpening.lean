module

import Silmaril.SSA.BasePreservation.DiscardName.Thms
import Silmaril.SSA.BasePreservation.InlineModel.Thms

/-! Opening unused generators in Neel Krishnaswami's base *ssa-v2*.
Use the five standard contracts, standard effects and empty axiom table.
See `docs/ssa/ssa-v2/current.md` and `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.BasePreservation.InlineOpening

open Ref SSA.Std BaseStructure Escape JointExits ObservedBlock.Example

variable (N : Type) [DecidableEq N] [Infinite N] (k : ℕ)

/-- Derive the equation under unused generators. Even on fresh inputs,
opening them gives an underivable equation at every exit of the same shape. -/
theorem equation (K : LTyR (model N) (Addr :: Params) (.arr .unit)) :
    let r := (inlined N k).c
    let t := RTm.specTm (input N) (output N k)
    Proven (.eqReg (.arr .unit .top .one) (.new r.wk) (.new t.wk) (input N)) ∧
      ¬ Proven (.eqReg K r.wk t.wk ((input N).wk.and .fresh)) := by
  obtain ⟨hr, ht⟩ := InlineModel.endpoints N k
  refine ⟨?_, InlineModel.not_at k K⟩
  exact DiscardName.close_eq (S := specs N) (fun _ _ _ _ h => h)
    (InlineModel.counterexample N k).1 (.subEffectReg (.forgetReg hr) (Fx.le_none _)) ht

/-- With an unused generator the scheduler retains its exact total grade.
At the ordinary weakened entry its body has no deterministic grade. -/
theorem typing (m : Mode) (ε : Fx) (hd : ε.det) :
    let L : LTyR (model N) Params (.arr .unit) := .arr .unit .top .one
    let r := InlineModel.program N k
    Proven (.reg .tot L (.new r.wk) (input N) Fx.detNb) ∧
      Proven (.eqReg L (.new r.wk) r (input N)) ∧
      ¬ Proven (wk Addr (InlineModel.regionTyping N k m ε)) := by
  obtain ⟨h, eq⟩ := DiscardName.of_wk (InlineModel.typing_counterexamples N k).1.1
    (InlineModel.region_nb N k)
  exact ⟨h, eq, (InlineModel.no_determinism N k m ε hd).1⟩

#print axioms equation
#print axioms typing

end SSA.BasePreservation.InlineOpening
