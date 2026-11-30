module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DefaultBoundary.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithConstructorCaseOperands.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.DefaultBoundary

/-! # Default Paper separation at the original two-exit poll

The existing observer marks term cases when evaluating primitive operands.
It validates all of default Paper, including cyclic equations. On these
literal CFGs it marks the constructor-known argument. The direct spelling
instead reaches outward exit one. Both computations have the same traces
in the original ordered model of TwoExitPoll.

The ordinary binder reductions are available in default Paper. One
constructor-operand beta step on the guarded row then identifies the
remaining spellings. The constructor-operand extension alone suffices,
so this equality already holds in WithAdministrativeReturns.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DefaultBoundary

open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

/-- Default Paper removes the variable alias and the unused unit binder
under the original feedback label. -/
theorem aliases_replay : Paper.Eqv [Bit] withAlias.written withKnown.written Exits :=
  aliases_replay_proof

/-- The exact missing conversion is constructor beta at the first
primitive scrutinee, with the repeat and exit continuations untouched. -/
theorem row_step : WithConstructorCaseOperands.Step [Bit, Bit] (withKnown.body.region id) (direct.body.region id) Labels :=
  row_step_proof

/-- The constructor-operand rule suffices at the literal cyclic endpoints. -/
theorem constructor_operands_replay :
    WithConstructorCaseOperands.Eqv [Bit] withAlias.written direct.written Exits :=
  (Paper.Extension.Eqv.paper aliases_replay).trans (.cfg registers (.refl entry_typed.hasType) (fun _ => row_step.replay))

/-- The pair already replays in the administrative-return quotient. -/
theorem administrative_replay :
    WithAdministrativeReturns.Eqv false [Bit] withAlias.written direct.written Exits :=
  WithAdministrativeReturns.ofConstructorOperands false constructor_operands_replay

/-- The original four-reply semantics agrees at every input, including all
traces through any number of backedges, with their ordered exit tags. -/
theorem same_trace : observe withAlias.written = observe direct.written :=
  funext fun g => (withAlias.observe_eq_iter g).trans (direct.observe_eq_iter g).symm

/-- The constructor case alone separates the whole CFGs in default Paper. -/
theorem known_ne_default : ¬ Paper.Eqv [Bit] withKnown.written direct.written Exits :=
  known_ne_default_proof

/-- The same observer validates unary return fusion with the binder marker
disabled, so unary fusion alone does not remove the constructor case. -/
theorem known_ne_unary :
    ¬ Paper.Extension.Eqv (Paper.UnaryReturn.Step (Φ := signature.Instr)) [Bit]
      withKnown.written direct.written Exits :=
  known_ne_unary_proof

/-- The original alias and direct spellings give a counterexample to
default replay reflection at this exact two-exit interface. -/
theorem not_default : ¬ Paper.Eqv [Bit] withAlias.written direct.written Exits :=
  fun h => known_ne_default (aliases_replay.symm.trans h)

/-- Trace equality fails to reflect even among spellings of this single poll. -/
theorem reflection_fails :
    ¬ (∀ p q : Spelling poll, observe p.written = observe q.written →
      Paper.Eqv [Bit] p.written q.written Exits) :=
  fun reflect => not_default (reflect withAlias direct same_trace)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DefaultBoundary
