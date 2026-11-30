module

public import Silmaril.Logic.Milawa.FirstSwitch.Defs
public import Silmaril.Logic.Milawa.Admission.Extension.Defs
import Silmaril.Proofs.Logic.Milawa.FirstSwitch

public section

namespace Silmaril.Milawa.FirstSwitch

theorem active_derivable {state : State} {appeal : Appeal}
    (accepted : state.check appeal = true) : BaselineDerivable state.history.context appeal.conclusion :=
  Proofs.active_derivable accepted

/-- An accepted successor VERIFY has a baseline witness in the pre-event context. -/
theorem level2_verify_derivable {state next : State} {raw : RawCommand} {event : VerifyEvent}
    (active : state.active = .level2) (accepted : state.admit raw (.verify event) = .ok next) :
    BaselineDerivable state.history.context event.statement :=
  Proofs.level2_verify_derivable active accepted

/-- Each ordered termination claim has a baseline witness with the new arity and
the prior logical assumptions, before the definition equation is installed. -/
theorem level2_define_derivable {state next : State} {raw : RawCommand}
    {event : Admission.DefineEvent}
    (active : state.active = .level2) (accepted : state.admit raw (.define event) = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals
      (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f :=
  Proofs.level2_define_derivable active accepted

/-- Successful graph VERIFY proves the exact announced conclusion in the prior context. -/
theorem dag_verify_derivable {state next : State} {raw : RawCommand} {statement : Formula}
    {dag : Level2.Dag} (accepted : state.admitDagVerify raw statement dag = .ok next) :
    BaselineDerivable state.history.context statement :=
  Proofs.dag_verify_derivable accepted

/-- Every graph termination root proves its ordered original obligation with only
the proposed arity added to the prior context. -/
theorem dag_define_derivable {state next : State} {definition : Admission.DefineEvent}
    {dag : Level2.Dag} (accepted : state.admitDagDefine definition dag = .ok next) :
    ∃ ready, state.history.prepare definition.name definition.formals
      (.function definition.formals definition.rawBody) = .ok ready ∧
      ∀ f ∈ definition.obligations, BaselineDerivable ready.context f :=
  Proofs.dag_define_derivable accepted

/-- The graph VERIFY has a baseline proof of exactly the same state transition. -/
theorem dag_verify_refines {state next : State} {raw : RawCommand} {statement : Formula}
    {dag : Level2.Dag} (accepted : state.admitDagVerify raw statement dag = .ok next) :
    ∃ proof, (Admission.Event.verify ⟨"", statement, proof⟩).admit state.history = .ok next.history :=
  Proofs.dag_verify_refines accepted

/-- The baseline witnesses occupy exactly the original ordered termination slots. -/
theorem dag_define_refines {state next : State} {definition : Admission.DefineEvent}
    {dag : Level2.Dag} (accepted : state.admitDagDefine definition dag = .ok next) :
    ∃ proofs, { definition with appeals := proofs }.admit state.history = .ok next.history :=
  Proofs.dag_define_refines accepted

/-- Switching requires checked predecessor receipts and preserves the entire history state. -/
theorem switch_authorized {state next : State} {name : String}
    (accepted : state.switch name = .ok next) :
    state.active = .predecessor ∧ name = candidate ∧
      state.history.context.arities.lookup name = some 4 ∧
      state.history.definitions.lookup name = some (.function formals body.toObject) ∧
      state.candidateRecord.isSome = true ∧ state.fidelityRecord.isSome = true ∧
      Staged.fidelity name ∈ state.history.context.theorems ∧
      next = { state with active := .level2 } :=
  Proofs.switch_authorized accepted

/-- The authorized change of checker preserves model existence for the same history. -/
theorem switch_hasModel {state next : State} {name : String}
    (model : state.history.HasModel) (accepted : state.switch name = .ok next) :
    next.history.HasModel :=
  Proofs.switch_hasModel model accepted

/-- Evaluation of the checked wrapper body exposes exactly the delegated source call. -/
theorem wrapper_value (receipt : DefinitionReceipt) (interpret : Interpretation)
    (x axioms thms atbl : Object) :
    receipt.event.body.eval interpret (bindValues receipt.event.formals [x, axioms, thms, atbl]) =
      interpret flagChecker [.symbol "PROOF", x, axioms, thms, atbl] :=
  Proofs.wrapper_value receipt interpret x axioms thms atbl

/-- One evaluation step of the translated source flag body at PROOF. -/
theorem flag_proof_body_value (fallback : Interpretation) (x axioms thms atbl : Object) :
    (Admission.translateTerm flagBody).map (fun term =>
      term.eval (baseInterpretation fallback)
        (bindValues ("FLAG" :: formals) [.symbol "PROOF", x, axioms, thms, atbl])) =
    .ok (if fallback "LEVEL2.STEP-OKP" [x, axioms, thms, atbl] = .nil then .nil
      else fallback flagChecker
        [.symbol "LIST", fallback "LOGIC.SUBPROOFS" [x], axioms, thms, atbl]) :=
  Proofs.flag_proof_body_value fallback x axioms thms atbl

/-- One evaluation step of the translated source flag body at LIST. -/
theorem flag_list_body_value (fallback : Interpretation) (x axioms thms atbl : Object) :
    (Admission.translateTerm flagBody).map (fun term =>
      term.eval (baseInterpretation fallback)
        (bindValues ("FLAG" :: formals) [.symbol "LIST", x, axioms, thms, atbl])) =
    .ok (if x.isCons then
        if fallback flagChecker [.symbol "PROOF", x.car, axioms, thms, atbl] = .nil then .nil
        else fallback flagChecker [.symbol "LIST", x.cdr, axioms, thms, atbl]
      else .symbol "T") :=
  Proofs.flag_list_body_value fallback x axioms thms atbl

theorem realized_wrapper (receipt : DefinitionReceipt) (interpret : Interpretation)
    (realized : receipt.event.Realizes interpret) (x axioms thms atbl : Object) :
    interpret candidate [x, axioms, thms, atbl] =
      interpret flagChecker [.symbol "PROOF", x, axioms, thms, atbl] :=
  Proofs.realized_wrapper receipt interpret realized x axioms thms atbl

/-- The remaining executable correspondence factors into the source flag result
and witness production for direct acceptance, at the same inputs. -/
theorem candidate_agreement_of_flag (receipt : DefinitionReceipt) (interpret : Interpretation)
    (realized : receipt.event.Realizes interpret)
    (x axioms thms atbl : Object) (ctx : Context) (appeal : Appeal)
    (flag : interpret flagChecker [.symbol "PROOF", x, axioms, thms, atbl] ≠ .nil ↔
      Level2.check ctx appeal = true)
    (complete : Level2.check ctx appeal = true → Level2.checked ctx appeal = true) :
    interpret candidate [x, axioms, thms, atbl] ≠ .nil ↔ Level2.checked ctx appeal = true :=
  Proofs.candidate_agreement_of_flag receipt interpret realized x axioms thms atbl ctx appeal flag complete

/-- The exact fidelity VERIFY establishes validity in a compatible model of its predecessor. -/
theorem fidelity_valid {verify : VerifyEvent} {before after : Admission.State}
    {interpret : Interpretation} (exact : verify.statement = Staged.fidelity candidate)
    (prior : before.context.Valid interpret)
    (base : before.context.baseEval = true → interpret.BaseCompatible)
    (ordinal : before.context.induction = true → interpret.OrdinalCompatible)
    (accepted : (Admission.Event.verify verify).admit before = .ok after) :
    (Staged.fidelity candidate).Valid interpret :=
  Proofs.fidelity_valid exact prior base ordinal accepted

end Silmaril.Milawa.FirstSwitch
