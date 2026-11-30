module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.MinimalRepair.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DefaultBoundary.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.TwoExitPoll.MinimalRepair

/-! # Exact repair for the certified two-exit poll spellings

Distinct normal leaf labels exclude requests inside Bit producers.
Consequently the existing constructor-operand and unary-return rules
align the literal rows under default CFG congruence. The two separation
pairs show that neither rule alone suffices for the whole family.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.MinimalRepair

open DefaultBoundary (poll direct withKnown)
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

/-- Use only the join of constructor operand beta and unary return fusion
to reach the certified normal form under the original feedback label. -/
theorem canonical_replay {a : Poll} (p : Spelling a) :
    WithConstructorCaseOperands.WithUnaryReturn.Eqv [Bit] p.written a.canonical Exits :=
  canonical_replay_proof p

/-- Compare the original ordered traces with replay in the two-rule join. -/
theorem replay_iff_observe {a b : Poll} (p : Spelling a) (q : Spelling b) :
    WithConstructorCaseOperands.WithUnaryReturn.Eqv [Bit] p.written q.written Exits ↔
      observe p.written = observe q.written :=
  replay_iff_observe_proof p q

/-- Validity uses the existing locally small coherent shared-tensor,
central-unit strong Elgot Freyd model class. The ordered trace model is
a member of this class and distinguishes different certified polls. -/
theorem replay_iff_valid {a b : Poll} (p : Spelling a) (q : Spelling b) :
    WithConstructorCaseOperands.WithUnaryReturn.Eqv [Bit] p.written q.written Exits ↔
      Valid p.written_typed.hasType q.written_typed.hasType :=
  replay_iff_valid_proof p q

theorem observe_iff_valid {a b : Poll} (p : Spelling a) (q : Spelling b) :
    observe p.written = observe q.written ↔ Valid p.written_typed.hasType q.written_typed.hasType :=
  (replay_iff_observe p q).symm.trans (replay_iff_valid p q)

theorem nested_same_trace : observe withNestedLet.written = observe direct.written :=
  funext fun g => (withNestedLet.observe_eq_iter g).trans (direct.observe_eq_iter g).symm

/-- Constructor case operands alone leave the nested return producer
distinguishable in the contextual closure on the actual cyclic regions. -/
theorem nested_ne_constructor :
    ¬ WithConstructorCaseOperands.Eqv [Bit] withNestedLet.written direct.written Exits :=
  nested_ne_constructor_proof

theorem known_same_trace : observe withKnown.written = observe direct.written :=
  funext fun g => (withKnown.observe_eq_iter g).trans (direct.observe_eq_iter g).symm

theorem constructor_only_reflection_fails :
    ¬ (∀ p q : Spelling poll, observe p.written = observe q.written →
      WithConstructorCaseOperands.Eqv [Bit] p.written q.written Exits) :=
  fun reflect => nested_ne_constructor (reflect withNestedLet direct nested_same_trace)

theorem unary_only_reflection_fails :
    ¬ (∀ p q : Spelling poll, observe p.written = observe q.written →
      Paper.Extension.Eqv (Paper.UnaryReturn.Step (Φ := signature.Instr)) [Bit] p.written q.written Exits) :=
  fun reflect => DefaultBoundary.known_ne_unary (reflect withKnown direct known_same_trace)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.MinimalRepair
