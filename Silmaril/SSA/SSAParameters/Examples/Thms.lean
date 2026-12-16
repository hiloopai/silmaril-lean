module

public import Silmaril.SSA.SSAParameters.Examples.Defs
public import Silmaril.SSA.SSAParameters.Examples.Higher.Thms

/-! Regression checks for parameter changes and infeasible edges. -/

public section

namespace SSA.Parameters.Examples

/-- Successful simplification of the entry and one step certifies an unbounded loop. -/
theorem loop_invariant (dead : Rgn sig [.unit] (wide ++ narrow)) :
    Rgn.Eqv (.wh wide (.br .z (.inl .unit)) (original dead))
      (.wh narrow (.br .z .unit) optimized) := by
  refine leftTag.specialize_of_simplify optimized (original dead) _ _ 3 (by rfl') ?_
  intro A x
  cases x with | z => rfl' | s y => nomatch y

/-- Inspecting just the outer terminator would miss this capture. -/
theorem reject_capture : drop? capture = none := by rfl'

theorem remove_unused : (detect [bit] unused).1 = narrow := by rfl'

theorem preserve_body_effect :
    (detect [bit] unused).2.after .z =
      .let_ (.eop () .unit) (.br (.s .z) (.var .z)) := by rfl'

theorem has_incoming_edge : prune? (L := [bit]) 0 [.unit] [] known emptyBlocks = none := by rfl'

theorem remove_infeasible :
    prune? (L := [bit]) 1 [.unit] [] known emptyBlocks =
      some (.wh [] (.let_ (.eop () .unit) (.br .z (.var .z))) (fun _ x => nomatch x)) := by rfl'

theorem mixed_params : (detect [bit, bit, .zero] mixed).1 = [.unit, bit, .unit] := by rfl'

theorem second_target (env arg : Tm sig .pure [] bit) :
    Rgn.Eqv (targets.pass (targets.pack 1 env) arg) (.br (.s .z) (.pair env arg)) :=
  targets.pass_pack 1 env arg

end SSA.Parameters.Examples
