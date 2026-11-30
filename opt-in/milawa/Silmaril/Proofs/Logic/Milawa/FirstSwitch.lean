module

public import Silmaril.Logic.Milawa.FirstSwitch.Defs
import all Silmaril.Logic.Milawa.Admission.Syntax
public import Silmaril.Logic.Milawa.Admission.Thms
public import Silmaril.Logic.Milawa.Level2.Thms
import Silmaril.Logic.Milawa.Level2.Dag.Thms
public import Silmaril.Logic.Milawa.Admission.Extension.Defs

public section

namespace Silmaril.Milawa.FirstSwitch.Proofs

theorem active_derivable {state : State} {appeal : Appeal}
    (accepted : state.check appeal = true) : BaselineDerivable state.history.context appeal.conclusion := by
  cases active : state.active with
  | predecessor => exact ⟨appeal, by simpa [State.check, active] using accepted, rfl⟩
  | level2 => exact Level2.checked_derivable (by simpa [State.check, active] using accepted)

theorem level2_verify_derivable {state next : State} {raw : RawCommand} {event : VerifyEvent}
    (active : state.active = .level2) (accepted : state.admit raw (.verify event) = .ok next) :
    BaselineDerivable state.history.context event.statement := by
  simp only [State.admit, active] at accepted
  split at accepted
  · contradiction
  · rename_i conclusions
    split at accepted
    · contradiction
    · split at accepted
      · contradiction
      · rename_i checked
        have claims : raw.exactConclusion = true ∧ event.statement = event.appeal.conclusion := by
          simpa using conclusions
        have proof : state.check event.appeal = true := by simpa using checked
        rw [claims.2]
        exact active_derivable proof

theorem level2_define_derivable {state next : State} {raw : RawCommand}
    {event : Admission.DefineEvent}
    (active : state.active = .level2) (accepted : state.admit raw (.define event) = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals
      (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f := by
  let check := fun (ctx : Context) (proofs : List Appeal) => proofs.all (Level2.checked ctx)
  simp only [State.admit, active] at accepted
  cases checked : event.admit state.history check with
  | error => simp [check, checked, Bind.bind, Except.bind] at accepted
  | ok history =>
    obtain ⟨ready, prep, order, proofs⟩ := Admission.DefineEvent.admit_obligations checked
    refine ⟨ready, prep, ?_⟩
    rw [← order]
    intro f mem
    obtain ⟨appeal, used, rfl⟩ := List.mem_map.mp mem
    exact Level2.checked_derivable (List.all_eq_true.mp proofs appeal used)

theorem dag_verify_derivable {state next : State} {raw : RawCommand} {statement : Formula}
    {dag : Level2.Dag} (accepted : state.admitDagVerify raw statement dag = .ok next) :
    BaselineDerivable state.history.context statement := by
  simp only [State.admitDagVerify] at accepted
  split at accepted
  · contradiction
  · split at accepted
    · contradiction
    · split at accepted
      · contradiction
      · split at accepted
        · contradiction
        · rename_i checked
          exact Level2.Dag.derivable (not_not.mp checked) statement (by simp)

theorem dag_define_derivable {state next : State} {definition : Admission.DefineEvent}
    {dag : Level2.Dag} (accepted : state.admitDagDefine definition dag = .ok next) :
    ∃ ready, state.history.prepare definition.name definition.formals
      (.function definition.formals definition.rawBody) = .ok ready ∧
      ∀ f ∈ definition.obligations, BaselineDerivable ready.context f := by
  by_cases active : state.active = .level2
  · cases claims : dag.claims with
    | none => simp [State.admitDagDefine, active, claims] at accepted
    | some formulas =>
      cases admitted : definition.admitWith state.history formulas
          (fun ctx => decide (dag.check ctx = some formulas)) with
      | error => simp [State.admitDagDefine, active, claims, admitted, Except.map] at accepted
      | ok history =>
        obtain ⟨ready, prep, ordered, checked⟩ := Admission.DefineEvent.admitWith_obligations admitted
        exact ⟨ready, prep, ordered ▸ Level2.Dag.derivable (of_decide_eq_true checked)⟩
  · simp [State.admitDagDefine, active] at accepted

theorem dag_verify_refines {state next : State} {raw : RawCommand} {statement : Formula}
    {dag : Level2.Dag} (accepted : state.admitDagVerify raw statement dag = .ok next) :
    ∃ proof, (Admission.Event.verify ⟨"", statement, proof⟩).admit state.history = .ok next.history := by
  obtain ⟨proof, checked, conclusion⟩ := dag_verify_derivable accepted
  refine ⟨proof, ?_⟩
  simp only [State.admitDagVerify] at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  cases accepted
  simp [Admission.Event.admit, Admission.Event.admitWith, VerifyEvent.applyWith, checked, conclusion]

private theorem ordered_witnesses {ctx : Context} (claims : List Formula)
    (proved : ∀ f ∈ claims, BaselineDerivable ctx f) :
    ∃ proofs, proofs.map Appeal.conclusion = claims ∧ Appeal.checkList ctx proofs = true := by
  induction claims with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons head tail ih =>
    obtain ⟨proof, checked, exactClaim⟩ := proved head (by simp)
    obtain ⟨rest, order, checks⟩ := ih (fun f mem => proved f (List.mem_cons_of_mem _ mem))
    exact ⟨proof :: rest, by simp [exactClaim, order],
      by simp [Appeal.checkList_cons, checked, checks]⟩

theorem dag_define_refines {state next : State} {definition : Admission.DefineEvent}
    {dag : Level2.Dag} (accepted : state.admitDagDefine definition dag = .ok next) :
    ∃ proofs, { definition with appeals := proofs }.admit state.history = .ok next.history := by
  by_cases active : state.active = .level2
  · cases claims : dag.claims with
    | none => simp [State.admitDagDefine, active, claims] at accepted
    | some formulas =>
      cases admitted : definition.admitWith state.history formulas
          (fun ctx => decide (dag.check ctx = some formulas)) with
      | error => simp [State.admitDagDefine, active, claims, admitted, Except.map] at accepted
      | ok history =>
        simp only [State.admitDagDefine, active, ne_eq, not_true_eq_false, ite_false,
          claims, admitted, Except.map, Except.ok.injEq] at accepted
        subst next
        exact Admission.DefineEvent.admitWith_witness admitted (fun _ checked =>
          ordered_witnesses formulas (Level2.Dag.derivable (of_decide_eq_true checked)))
  · simp [State.admitDagDefine, active] at accepted

theorem switch_authorized {state next : State} {name : String}
    (accepted : state.switch name = .ok next) :
    state.active = .predecessor ∧ name = candidate ∧
      state.history.context.arities.lookup name = some 4 ∧
      state.history.definitions.lookup name = some (.function formals body.toObject) ∧
      state.candidateRecord.isSome = true ∧ state.fidelityRecord.isSome = true ∧
      Staged.fidelity name ∈ state.history.context.theorems ∧
      next = { state with active := .level2 } := by
  by_cases active : state.active = .predecessor <;> simp [State.switch, active] at accepted
  by_cases target : name = candidate <;> simp [target] at accepted
  by_cases arity : state.history.context.arities.lookup candidate = some 4 <;> simp [arity] at accepted
  by_cases definition :
      state.history.definitions.lookup candidate = some (.function formals body.toObject) ∧
        state.candidateRecord.isSome = true <;> simp [definition] at accepted
  by_cases fidelity :
      state.fidelityRecord.isSome = true ∧ Staged.fidelity candidate ∈ state.history.context.theorems <;>
    simp [fidelity] at accepted
  subst_vars
  exact ⟨active, rfl, arity, definition.1, definition.2, fidelity.1, fidelity.2, rfl⟩

theorem switch_hasModel {state next : State} {name : String}
    (model : state.history.HasModel) (accepted : state.switch name = .ok next) :
    next.history.HasModel := by
  rw [(switch_authorized accepted).2.2.2.2.2.2.2]
  exact model

theorem wrapper_value (receipt : DefinitionReceipt) (interpret : Interpretation)
    (x axioms thms atbl : Object) :
    receipt.event.body.eval interpret (bindValues receipt.event.formals [x, axioms, thms, atbl]) =
      interpret flagChecker [.symbol "PROOF", x, axioms, thms, atbl] := by
  rw [receipt.pinned.2.1, receipt.pinned.2.2.2]
  rfl

theorem flag_proof_body_value (fallback : Interpretation) (x axioms thms atbl : Object) :
    (Admission.translateTerm flagBody).map (fun term =>
      term.eval (baseInterpretation fallback)
        (bindValues ("FLAG" :: formals) [.symbol "PROOF", x, axioms, thms, atbl])) =
    .ok (if fallback "LEVEL2.STEP-OKP" [x, axioms, thms, atbl] = .nil then .nil
      else fallback flagChecker
        [.symbol "LIST", fallback "LOGIC.SUBPROOFS" [x], axioms, thms, atbl]) := by rfl

theorem flag_list_body_value (fallback : Interpretation) (x axioms thms atbl : Object) :
    (Admission.translateTerm flagBody).map (fun term =>
      term.eval (baseInterpretation fallback)
        (bindValues ("FLAG" :: formals) [.symbol "LIST", x, axioms, thms, atbl])) =
    .ok (if x.isCons then
        if fallback flagChecker [.symbol "PROOF", x.car, axioms, thms, atbl] = .nil then .nil
        else fallback flagChecker [.symbol "LIST", x.cdr, axioms, thms, atbl]
      else .symbol "T") := by cases x <;> rfl

theorem realized_wrapper (receipt : DefinitionReceipt) (interpret : Interpretation)
    (realized : receipt.event.Realizes interpret) (x axioms thms atbl : Object) :
    interpret candidate [x, axioms, thms, atbl] =
      interpret flagChecker [.symbol "PROOF", x, axioms, thms, atbl] := by
  have value := realized [x, axioms, thms, atbl] (by rw [receipt.pinned.2.1]; rfl)
  rw [receipt.pinned.1] at value
  exact value.trans (wrapper_value receipt interpret x axioms thms atbl)

theorem candidate_agreement_of_flag (receipt : DefinitionReceipt) (interpret : Interpretation)
    (realized : receipt.event.Realizes interpret)
    (x axioms thms atbl : Object) (ctx : Context) (appeal : Appeal)
    (flag : interpret flagChecker [.symbol "PROOF", x, axioms, thms, atbl] ≠ .nil ↔
      Level2.check ctx appeal = true)
    (complete : Level2.check ctx appeal = true → Level2.checked ctx appeal = true) :
    interpret candidate [x, axioms, thms, atbl] ≠ .nil ↔ Level2.checked ctx appeal = true := by
  rw [realized_wrapper receipt interpret realized]
  refine ⟨fun accepts => complete (flag.mp accepts), fun accepts => flag.mpr ?_⟩
  cases proof : Level2.witness ctx appeal with
  | none => simp [Level2.checked, proof] at accepts
  | some witness => exact (Level2.witness_spec proof).1

theorem fidelity_valid {verify : VerifyEvent} {before after : Admission.State}
    {interpret : Interpretation} (exact : verify.statement = Staged.fidelity candidate)
    (prior : before.context.Valid interpret)
    (base : before.context.baseEval = true → interpret.BaseCompatible)
    (ordinal : before.context.induction = true → interpret.OrdinalCompatible)
    (accepted : (Admission.Event.verify verify).admit before = .ok after) :
    (Staged.fidelity candidate).Valid interpret := by
  change (match verify.apply before.context with
    | none => Except.error "VERIFY proof rejected"
    | some ctx => Except.ok { before with context := { ctx with
        theorems := Admission.insertFormula verify.statement before.context.theorems } }) = Except.ok after at accepted
  cases checked : verify.apply before.context <;> simp [checked] at accepted
  have valid := (VerifyEvent.apply_sound prior base ordinal checked).1
  simpa [exact] using valid

end Silmaril.Milawa.FirstSwitch.Proofs
