module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.MinimalRepair.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DefaultBoundary.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BoundSimulation.Obstruction.PairSequencing.Soundness

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.MinimalRepair

open Silmaril.Isotope.LambdaSSA
open DefaultBoundary (direct withKnown)
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem canonical_replay_proof {a : Poll} (p : Spelling a) :
    WithConstructorCaseOperands.WithUnaryReturn.Eqv [Bit] p.written a.canonical Exits := by
  refine .cfg registers (.refl entry_typed.hasType) (fun _ => ?_)
  have distinct : a.normal.exitOrder.Nodup := by
    cases a with
    | mk first repeatRight second exitSwap =>
      cases first <;> cases repeatRight <;> cases second <;> cases exitSwap <;>
        decide
  have h := p.body.normalize_eqv_of_nodup id (p.normalizes.symm ▸ distinct)
  rwa [p.normalizes] at h

private theorem valid_of_repair {r s : Region signature.Instr}
    (h : WithConstructorCaseOperands.WithUnaryReturn.Eqv [Bit] r s Exits)
    (hr : HasType [Bit] r Exits) (hs : HasType [Bit] s Exits) : Valid hr hs :=
  valid_of_eqv false (ofAdministrativeReturns false
    (h.mapSeed (fun e => e.elim (fun h => .inr (.inl h)) (fun h => .inl (.inr h))))) hr hs

theorem replay_iff_observe_proof {a b : Poll} (p : Spelling a) (q : Spelling b) :
    WithConstructorCaseOperands.WithUnaryReturn.Eqv [Bit] p.written q.written Exits ↔
      observe p.written = observe q.written := by
  constructor
  · intro h
    exact funext (observe_eq_of_valid (valid_of_repair h p.written_typed.hasType q.written_typed.hasType))
  · intro h
    cases p.poll_eq_of_observe q (congrFun h false)
    exact (canonical_replay_proof p).trans (canonical_replay_proof q).symm

theorem replay_iff_valid_proof {a b : Poll} (p : Spelling a) (q : Spelling b) :
    WithConstructorCaseOperands.WithUnaryReturn.Eqv [Bit] p.written q.written Exits ↔
      Valid p.written_typed.hasType q.written_typed.hasType := by
  constructor
  · exact fun h => valid_of_repair h p.written_typed.hasType q.written_typed.hasType
  · exact fun h => (replay_iff_observe_proof p q).2 (funext (observe_eq_of_valid h))

open _root_.Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BoundSimulation.Obstruction.Observer
  (Env EnvTy cfgRun cfgRun_local cfgRun_fault cfgRun_out)
open _root_.Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BoundSimulation.Obstruction.PairSequencing.Observer
  (TermObservation SameWith evalRegionWith evalTermWith extension_same evalValue evalTerm_subst
    RealizesWith value_startsLet value_not_computed)
open scoped Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BoundSimulation.Obstruction.Observer.CanonicalUnit

/-- Mark nested unary lets used as region let scrutinees. Constructor beta
at a call remains sound because its injected payload is a branch value. -/
private def observation : TermObservation (α := Empty) signature.Instr where
  boundUnaryLet := true
  evaluateCallOperand := true
  callResult
    | .ask false => some (.inl (.inr .unit))
    | .ask true => some (.inr (.inl .unit))
  callResult_typed p _ _ h := by
    cases p with
    | ask label =>
      cases label <;> cases Option.some.inj h
      · exact .inl (.inr .unit)
      · exact .inr (.inl .unit)

private def input : Env := fun _ => .inl .unit

private theorem input_typed : EnvTy [Bit] input := by
  intro i A h
  cases i with
  | zero => cases Option.some.inj h; exact .inl .unit
  | succ i => simp [At] at h

private theorem operand_same {Γ : VCtx (Ty Empty)} {a b : Tm signature.Instr} {D : Ty Empty}
    (h : WithConstructorCaseOperands.OperandBeta Γ a b D) {env : Env} (he : EnvTy Γ env) :
    evalTermWith observation a env = evalTermWith observation b env := by
  cases h with
  | left ha hl hr =>
    obtain ⟨w, ew, _⟩ := evalValue (observation := observation) ha he
    rw [evalTerm_subst (observation := observation) _ (RealizesWith.single ew (value_not_computed ha))]
    simp [evalTermWith, show observation.caseTerm = false from rfl, value_startsLet ha, ew]
  | right ha hl hr =>
    obtain ⟨w, ew, _⟩ := evalValue (observation := observation) ha he
    rw [evalTerm_subst (observation := observation) _ (RealizesWith.single ew (value_not_computed ha))]
    simp [evalTermWith, show observation.caseTerm = false from rfl, value_startsLet ha, ew]

private theorem constructor_same {Γ L : List (Ty Empty)} {r s : Region signature.Instr}
    (h : WithConstructorCaseOperands.Step Γ r s L) : SameWith observation Γ r s := by
  cases h with
  | letCall p h hk =>
    intro env he
    simp only [evalRegionWith, evalTermWith, show observation.evaluateCallOperand = true from rfl,
      ↓reduceIte, operand_same h he]
    rfl
  | caseCall p h hout hl hr =>
    intro env he
    simp only [evalRegionWith, evalTermWith, show observation.evaluateCallOperand = true from rfl,
      ↓reduceIte, operand_same h he]

private theorem nested_fault : evalRegionWith observation withNestedLet.written input = .fault := by
  let row := fun (_ : Fin 1) v =>
    evalRegionWith observation (withNestedLet.body.region id) (Semantics.extend input v)
  change cfgRun 1 row (.jump 0 (.inl .unit)) false = .fault
  rw [cfgRun_local _ _ (by decide)]
  have fault : row 0 (.inl .unit) = .fault := rfl
  rw [fault, cfgRun_fault]

private theorem direct_exit :
    evalRegionWith observation direct.written input = .jump 1 (.inl .unit) := by
  let row := fun (_ : Fin 1) v =>
    evalRegionWith observation (direct.body.region id) (Semantics.extend input v)
  change cfgRun 1 row (.jump 0 (.inl .unit)) false = .jump 1 (.inl .unit)
  rw [cfgRun_local _ _ (by decide)]
  have reached : row 0 (.inl .unit) = .jump 2 (.inl .unit) := rfl
  rw [reached, cfgRun_out _ _ (by decide)]

theorem nested_ne_constructor_proof :
    ¬ WithConstructorCaseOperands.Eqv [Bit] withNestedLet.written direct.written Exits := by
  intro h
  have eq := extension_same constructor_same h input input_typed
  rw [nested_fault, direct_exit] at eq
  cases eq

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.MinimalRepair
