module

public import Silmaril.Proofs.Languages.Starlark.Functions.Comprehensions.Lowering
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Source.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Comprehensions

open Silmaril.Languages.Starlark (AugmentedOp Binding LogicalOp)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Comprehensions
open Silmaril.Languages.Starlark.Functions.Lowering
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Proofs.Languages.Starlark.Functions.Lowering
  (atomScope write_slots KeepsScope scopeBind scopePure actionInsertDisplayEntry indexAction)

private abbrev Agrees (program : Program) (available : List DeclarationId) (first second : Body) :=
  ∀ state, ScratchFree state →
    denoteBody program available first state = denoteBody program available second state

private theorem sequenceDenotation (program : Program) (available : List DeclarationId)
    (first rest : Body) (state : State) :
    denoteBody program available (.seq first rest) state =
      Outcome.resume (denoteBody program available first state) fun
      | .next => denoteBody program available rest
      | signal => pure signal := by rw [denoteBody]; rfl

private theorem seq_agrees {program : Program} {available : List DeclarationId}
    {first first' rest rest' : Body}
    (before : Exact program available first first') (after : Agrees program available rest rest') :
    Agrees program available (.seq first rest) (.seq first' rest') := by
  intro state free
  obtain ⟨equal, slots⟩ := before state free
  rw [sequenceDenotation, sequenceDenotation, ← equal]
  cases ran : denoteBody program available first state with
  | error => rfl
  | ok flow next =>
    cases flow with
    | next =>
      rw [ran] at slots
      exact after next (fun index => (congrFun slots (temporary index)).trans (free index))
    | breakLoop | continueLoop | returned => rfl

private theorem scope_exact {program : Program} {available : List DeclarationId}
    {first second : Body} (target : Binding) (inside : Agrees program available first second) :
    Exact program available (.assignScoped target [] first) (.assignScoped target [] second) := by
  intro state free
  rw [denoteBody.eq_def program available (.assignScoped _ _ first),
    denoteBody.eq_def program available (.assignScoped _ _ second)]
  let out := denoteBody program available first state
  change completeCall state (some target) out =
    completeCall state (some target) (denoteBody program available second state) ∧
    (finishState (completeCall state (some target) out)).slots = state.slots
  refine ⟨congrArg (completeCall state (some target)) (inside state free), ?_⟩
  cases out with
  | error => rfl
  | ok flow next =>
    change ((restoreCaller state next).write target (callValue flow)).slots = _
    exact write_slots _ _ _

private theorem branchDenotation (program : Program) (available : List DeclarationId)
    (test : Silmaril.Languages.Starlark.Lists.Expr) (yes no : Body) (state : State) :
    denoteBody program available (.branch test yes no) state =
      Outcome.resume (Outcome.resume (denote test state) truth) (fun flag next =>
        if flag then denoteBody program available yes next else denoteBody program available no next) := by
  rw [denoteBody] <;> rfl

private theorem branch_agrees {program : Program} {available : List DeclarationId}
    {yes no yes' no' : Body} (selected : Agrees program available yes yes')
    (skipped : Agrees program available no no') :
    Agrees program available (.branch (readSaved expressionSlot) yes no)
      (.branch (readSaved expressionSlot) yes' no') := by
  intro state free
  have visible : ¬ Scratch 0 expressionSlot := by
    rintro ⟨index, _, equal⟩
    have := congrArg Binding.scope equal
    contradiction
  have scope := (atomScope (.bound visible) state).2
  change (finishState (denote (readSaved expressionSlot) state)).slots = state.slots at scope
  rw [branchDenotation, branchDenotation]
  cases ran : denote (readSaved expressionSlot) state with
  | error => rfl
  | ok value next =>
    rw [ran] at scope
    simp only [Outcome.resume]
    have tested := truth_finishState value next
    cases checked : truth value next with
    | error => rfl
    | ok flag final =>
      rw [checked] at tested
      have kept := (congrArg State.slots tested).trans scope
      cases flag with
      | false => exact skipped final (fun index => (congrFun kept (temporary index)).trans (free index))
      | true => exact selected final (fun index => (congrFun kept (temporary index)).trans (free index))

private theorem argument_agrees {program : Program} {available : List DeclarationId} {α : Type}
    (operands : List α) (source lowered : α → Binding → Body)
    (related : ∀ item ∈ operands, ∀ target, Exact program available (source item target) (lowered item target))
    (index : Nat) (dispatch : List Silmaril.Languages.Starlark.Lists.Expr → Body) :
    Agrees program available (stageArguments index (operands.map source) dispatch)
      (stageArguments index (operands.map lowered) dispatch) := by
  induction operands generalizing index dispatch with
  | nil => exact fun _ _ => rfl
  | cons item rest ih =>
    exact seq_agrees (related item (by simp) _)
      (ih (fun item member => related item (List.mem_cons_of_mem _ member)) _ _)

private theorem insert_exact {program : Program} {available : List DeclarationId} :
    Exact program available (.insertDictEntry expressionSlot (argumentSlot 0) (argumentSlot 1))
      (.insertDictEntry expressionSlot (argumentSlot 0) (argumentSlot 1)) := by
  intro state _
  refine ⟨rfl, ?_⟩
  rw [denoteBody]
  have keep : KeepsScope (insertDictEntry expressionSlot (argumentSlot 0) (argumentSlot 1)) :=
    scopeBind (savedReadScope expressionSlot) fun receiver =>
      scopeBind (savedReadScope (argumentSlot 0)) fun key =>
        scopeBind (savedReadScope (argumentSlot 1)) fun value =>
          scopeBind (actionInsertDisplayEntry receiver key value).2 fun () => scopePure Flow.next
  exact (keep state).2

private theorem entries_agree {program : Program} {available : List DeclarationId} {α : Type}
    (entries : List α) (source lowered : α → (Binding → Body) × (Binding → Body))
    (keys : ∀ item ∈ entries, Exact program available
      ((source item).1 (argumentSlot 0)) ((lowered item).1 (argumentSlot 0)))
    (values : ∀ item ∈ entries, Exact program available
      ((source item).2 (argumentSlot 1)) ((lowered item).2 (argumentSlot 1))) (rest : Body) :
    Agrees program available
      ((entries.map source).foldr (fun (key, value) tail => stageDisplayEntry key value tail) rest)
      ((entries.map lowered).foldr (fun (key, value) tail => stageDisplayEntry key value tail) rest) := by
  induction entries with
  | nil => exact fun _ _ => rfl
  | cons entry entries ih =>
    exact seq_agrees (keys entry (by simp)) (seq_agrees (values entry (by simp))
      (seq_agrees insert_exact (ih
        (fun item member => keys item (List.mem_cons_of_mem _ member))
        (fun item member => values item (List.mem_cons_of_mem _ member)))))

theorem closureWithDefaults_compile (stages : ExpressionStages) (target : Binding)
    (id : DeclarationId) (defaults : List (Binding × Expression)) :
    (Expression.closureWithDefaults id defaults).compile stages target =
      definitionWithDefaults stages target id defaults := by
  rw [Expression.compile.eq_def, definitionWithDefaults]
  change closureWithStages target id defaults.attach (fun item => item.val.2.compile stages (defaultSlot item.val.1)) = _
  unfold closureWithStages
  apply congrArg (Body.assignScoped target [])
  rw [List.foldr_attach (l := defaults)
    (f := fun (item : Binding × Expression) rest => Body.seq (item.2.compile stages (defaultSlot item.1)) rest)] <;> rfl

private theorem definition_stage_agreement (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression)) (start : Nat)
    (stages : ∀ item ∈ defaults, Exact program available
      (item.2.compile directStages (defaultSlot item.1))
      (item.2.compile (loweredStages start) (defaultSlot item.1))) :
    Exact program available (definitionWithDefaults directStages target id defaults)
      (definitionWithDefaults (loweredStages start) target id defaults) := by
  unfold definitionWithDefaults
  apply scope_exact target
  induction defaults with
  | nil => exact fun _ _ => rfl
  | cons item rest ih =>
    exact seq_agrees (stages item (by simp)) (ih (fun default member => stages default (List.mem_cons_of_mem _ member)))

theorem expression_exact (program : Program) (available : List DeclarationId)
    (expr : Expression) (admitted : expr.Admitted) (target : Binding) (start : Nat) :
    Exact program available (expr.body target) (expr.lower target start) := by
  unfold Expression.body Expression.lower
  rw [Expression.compile.eq_def directStages expr, Expression.compile.eq_def (loweredStages start) expr]
  cases admitted with
  | plain admitted => exact stage admitted target start
  | list outer inner locals => exact list_exact _ target start outer inner locals
  | dict outer inner locals => exact dict_exact _ target start outer inner locals
  | @listClauses locals first iterable rest outer clauses head safe =>
    apply scopedBodies_exact target [] locals first (stage (.atom (.list .empty)) resultSlot start)
      (expression_exact program available iterable outer operandSlot start) (by simp) safe
    apply clauses_exact
    · exact listYield_exact head start
    · intro operand member
      have := rest.clauseOperandSize member
      exact expression_exact program available operand (clauses operand member) operandSlot start
  | @dictClauses locals first iterable rest outer clauses key value safe =>
    apply scopedBodies_exact target [keySlot] locals first (stage (.atom (.dict .noEntries)) resultSlot start)
      (expression_exact program available iterable outer operandSlot start) (by simpa using keyVisible) safe
    apply clauses_exact
    · exact dictYield_exact key value start
    · intro operand member
      have := rest.clauseOperandSize member
      exact expression_exact program available operand (clauses operand member) operandSlot start
  | @listComprehension locals first iterable rest outer clauses head safe =>
    apply scopedBodies_exact target [] locals first (stage (.atom (.list .empty)) resultSlot start)
      (expression_exact program available iterable outer operandSlot start) (by simp) safe
    apply clauses_exact
    · have := rest.headValueSize
      exact appendYield_exact (expression_exact program available rest.headValue head operandSlot start)
    · intro operand member
      have := rest.clauseOperandSize member
      exact expression_exact program available operand (clauses operand member) operandSlot start
  | @dictComprehension locals first iterable rest outer clauses key value safe =>
    apply scopedBodies_exact target [keySlot] locals first (stage (.atom (.dict .noEntries)) resultSlot start)
      (expression_exact program available iterable outer operandSlot start) (by simpa using keyVisible) safe
    apply clauses_exact
    · have headSize := rest.headValueSize
      have pairSize : sizeOf rest.headValue = 1 + sizeOf rest.headValue.1 + sizeOf rest.headValue.2 := by
        cases rest.headValue <;> rfl
      exact putYield_exact (expression_exact program available rest.headValue.1 key keySlot start)
        (expression_exact program available rest.headValue.2 value operandSlot start)
    · intro operand member
      have := rest.clauseOperandSize member
      exact expression_exact program available operand (clauses operand member) operandSlot start
  | listDisplay elements | tupleDisplay elements | scalarOp elements =>
    unfold compileSequence
    apply scope_exact target
    apply argument_agrees
    intro item _ destination
    have := List.sizeOf_lt_of_mem item.property
    exact expression_exact program available item.val (elements _ item.property) destination start
  | dictDisplay keys values =>
    unfold compileDictDisplay
    apply scope_exact target
    apply seq_agrees
    · intro state free
      exact ⟨rfl, (stage (.atom (.dict .noEntries)) expressionSlot start state free).2⟩
    apply entries_agree
    · intro item _
      obtain ⟨⟨key, value⟩, member⟩ := item
      have := (Lowering.entrySize member).1
      exact expression_exact program available key (keys _ member) (argumentSlot 0) start
    · intro item _
      obtain ⟨⟨key, value⟩, member⟩ := item
      have := (Lowering.entrySize member).2
      exact expression_exact program available value (values _ member) (argumentSlot 1) start
  | index receiver subscript | compare receiver subscript =>
    unfold compilePair
    apply scope_exact target
    exact seq_agrees (expression_exact program available _ receiver (argumentSlot 0) start)
      (seq_agrees (expression_exact program available _ subscript (argumentSlot 1) start) (fun _ _ => rfl))
  | slice operands =>
    unfold compileSequence
    apply scope_exact target
    apply argument_agrees
    intro item _ destination
    have := Silmaril.Languages.Starlark.Functions.Comprehensions.sliceOperandSize item.property
    exact expression_exact program available item.val (operands _ item.property) destination start
  | callPos callee arguments =>
    unfold compileCall
    apply scope_exact target
    apply seq_agrees (stage callee (argumentSlot 0) start)
    apply argument_agrees
    intro item _ destination
    have := List.sizeOf_lt_of_mem item.property
    exact expression_exact program available item.val (arguments _ item.property) destination start
  | @call callee positional keywords star starStar calleeAdmitted arguments =>
    unfold compileCall
    apply scope_exact target
    apply seq_agrees (expression_exact program available callee calleeAdmitted (argumentSlot 0) start)
    apply argument_agrees
    intro item _ destination
    have := callOperandSize callee positional keywords star starStar item.property
    exact expression_exact program available item.val (arguments _ item.property) destination start
  | branch test yes no =>
    apply scope_exact target
    apply seq_agrees (expression_exact program available _ test expressionSlot start)
    apply branch_agrees
    · exact seq_agrees (expression_exact program available _ yes expressionSlot start) (fun _ _ => rfl)
    · exact seq_agrees (expression_exact program available _ no expressionSlot start) (fun _ _ => rfl)
  | @logical op left right leftAdmitted rightAdmitted =>
    apply scope_exact target
    apply seq_agrees (expression_exact program available _ leftAdmitted expressionSlot start)
    have rightEq := seq_agrees (expression_exact program available right rightAdmitted expressionSlot start)
      (rest := returnSaved expressionSlot) (rest' := returnSaved expressionSlot) (fun _ _ => rfl)
    cases op with
    | and => exact branch_agrees rightEq (fun _ _ => rfl)
    | or => exact branch_agrees (fun _ _ => rfl) rightEq
  | negate operand =>
    unfold compileNegate
    apply scope_exact target
    exact seq_agrees (expression_exact program available _ operand expressionSlot start) (fun _ _ => rfl)
  | closure _ => exact scope_exact target (fun _ _ => rfl)
  | closureWithDefaults id defaults admitted =>
    rw [← Expression.compile.eq_def directStages (.closureWithDefaults id defaults),
      ← Expression.compile.eq_def (loweredStages start) (.closureWithDefaults id defaults),
      closureWithDefaults_compile, closureWithDefaults_compile]
    apply definition_stage_agreement
    intro item member
    have := List.sizeOf_lt_of_mem member
    have : sizeOf item.2 < sizeOf item := by cases item; simp; omega
    exact expression_exact program available item.2 (admitted item member) (defaultSlot item.1) start
termination_by sizeOf expr
decreasing_by all_goals first | assumption | (simp_wf <;> omega)

theorem return_exact (program : Program) (available : List DeclarationId)
    (expr : Expression) (admitted : expr.Admitted) (state : State) (free : ScratchFree state) (start : Nat) :
    denoteBody program available (expr.returnCode (loweredStages start)) state =
      denoteBody program available (expr.returnCode directStages) state :=
  (seq_agrees (expression_exact program available expr admitted expressionSlot start)
    (rest := returnSaved expressionSlot) (rest' := returnSaved expressionSlot) (fun _ _ => rfl) state free).symm

theorem assign_target_exact (program : Program) (available : List DeclarationId)
    (expr : Expression) (admitted : expr.Admitted) (target : LoopTarget)
    (state : State) (free : ScratchFree state) (start : Nat) :
    denoteBody program available (expr.assignTargetCode target (loweredStages start)) state =
      denoteBody program available (expr.assignTargetCode target directStages) state := by
  unfold Expression.assignTargetCode
  rw [denoteBody.eq_def program available (.assignTargetScoped target _),
    denoteBody.eq_def program available (.assignTargetScoped target _)]
  exact congrArg (completeTargetAssignment state target) (return_exact program available expr admitted state free start)

private theorem eval_scope_exact {program : Program} {available : List DeclarationId}
    {first second : Body} (inside : Agrees program available first second) :
    Exact program available (.evalScoped first) (.evalScoped second) := by
  intro state free
  rw [denoteBody.eq_def program available (.evalScoped first),
    denoteBody.eq_def program available (.evalScoped second)]
  let out := denoteBody program available first state
  change completeCall state none out = completeCall state none (denoteBody program available second state) ∧
    (finishState (completeCall state none out)).slots = state.slots
  exact ⟨congrArg (completeCall state none) (inside state free), by cases out <;> rfl⟩

private theorem set_index_stages_exact (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (receiverAdmitted : receiver.Admitted)
    (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (start : Nat) :
    Exact program available (setIndexCode receiver subscript rhs directStages)
      (setIndexCode receiver subscript rhs (loweredStages start)) := by
  unfold setIndexCode stageIndexedWrite
  apply eval_scope_exact
  exact seq_agrees (expression_exact program available rhs rhsAdmitted (argumentSlot 0) start)
    (seq_agrees (expression_exact program available receiver receiverAdmitted (argumentSlot 1) start)
      (seq_agrees (expression_exact program available subscript subscriptAdmitted (argumentSlot 2) start)
        (fun _ _ => rfl)))

theorem set_index_exact (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (receiverAdmitted : receiver.Admitted)
    (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (state : State) (free : ScratchFree state) (start : Nat) :
    denoteBody program available (setIndexCode receiver subscript rhs (loweredStages start)) state =
      denoteBody program available (setIndexCode receiver subscript rhs directStages) state :=
  ((set_index_stages_exact program available receiver subscript rhs receiverAdmitted subscriptAdmitted
    rhsAdmitted start) state free).1.symm

theorem set_index_rhs_failure (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (stages : ExpressionStages) (state failed : State) (error : Error)
    (ran : denoteBody program available (rhs.compile stages (argumentSlot 0)) state = .error error failed) :
    denoteBody program available (setIndexCode receiver subscript rhs stages) state =
      .error error (restoreCaller state failed) := by
  rw [setIndexCode, stageIndexedWrite, denoteBody]
  change completeCall state none (denoteBody program available (.seq _ _) state) = _
  rw [sequenceDenotation, ran]
  rfl

theorem stage_index_augment_exact (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (receiverAdmitted : receiver.Admitted)
    (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (state : State) (free : ScratchFree state) (start : Nat) (finish : Body) :
    denoteBody program available (stageIndexAugment receiver subscript rhs (loweredStages start) finish) state =
      denoteBody program available (stageIndexAugment receiver subscript rhs directStages finish) state := by
  have old : Exact program available readIndexForAdd readIndexForAdd := by
    apply assign_atom_exact
    exact scopeBind (savedReadScope (argumentSlot 0)) fun receiver =>
      scopeBind (savedReadScope (argumentSlot 1)) fun index => (indexAction receiver index).2
  unfold stageIndexAugment
  rw [denoteBody.eq_def program available (.evalScoped _),
    denoteBody.eq_def program available (.evalScoped _)]
  apply congrArg (completeCall state none)
  symm
  exact seq_agrees (expression_exact program available receiver receiverAdmitted (argumentSlot 0) start)
    (seq_agrees (expression_exact program available subscript subscriptAdmitted (argumentSlot 1) start)
      (seq_agrees old (seq_agrees (expression_exact program available rhs rhsAdmitted (argumentSlot 3) start)
        (fun _ _ => rfl)))) state free

theorem add_index_after_target (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (stages : ExpressionStages) (state afterReceiver afterIndex : State)
    (recv : denoteBody program available (receiver.compile stages (argumentSlot 0)) state =
      .ok .next afterReceiver)
    (index : denoteBody program available (subscript.compile stages (argumentSlot 1)) afterReceiver =
      .ok .next afterIndex) :
    denoteBody program available (addIndexCode receiver subscript rhs stages) state =
      completeCall state none (Outcome.resume (denoteBody program available readIndexForAdd afterIndex) fun
        | .next => denoteBody program available (.seq (rhs.compile stages (argumentSlot 3)) writeIndexSum)
        | signal => pure signal) := by
  rw [addIndexCode, stageIndexAugment, denoteBody]
  change completeCall state none (denoteBody program available (.seq _ _) state) = _
  rw [sequenceDenotation, recv]
  change completeCall state none (denoteBody program available (.seq _ _) afterReceiver) = _
  rw [sequenceDenotation, index]
  change completeCall state none (denoteBody program available (.seq _ _) afterIndex) = _
  rw [sequenceDenotation]
  rfl

theorem stage_name_augment_exact (program : Program) (available : List DeclarationId)
    (target : Binding) (rhs : Expression) (admitted : rhs.Admitted)
    (state : State) (free : ScratchFree state) (start : Nat) (apply : Body) :
    denoteBody program available (stageNameAugment target rhs (loweredStages start) apply) state =
      denoteBody program available (stageNameAugment target rhs directStages apply) state := by
  unfold stageNameAugment
  rw [denoteBody.eq_def program available (.assignScoped _ _ _),
    denoteBody.eq_def program available (.assignScoped _ _ _)]
  apply congrArg (completeCall state (some target))
  symm
  exact seq_agrees (assign_atom_exact (argumentSlot 0) (code := readSaved target) (savedReadScope target))
    (seq_agrees (expression_exact program available rhs admitted (argumentSlot 1) start)
      (fun _ _ => rfl)) state free

private theorem patternSlot_visible (depth index : Nat) : ¬ Scratch 0 (patternSlot depth index) := by
  rintro ⟨slot, _, equal⟩
  have := congrArg Binding.scope equal
  contradiction

mutual
private theorem pattern_exact (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (admitted : pattern.Admitted) (saved : Binding) (depth : Nat)
    (visible : ¬ Scratch 0 saved) (start : Nat) :
    Exact program available (pattern.code directStages.plain saved depth) (pattern.code (loweredStages start).plain saved depth) := by
  cases admitted with
  | name binding =>
    simpa only [AssignmentPattern.code] using
      (assign_atom_exact (program := program) (available := available) binding
        (code := readSaved saved) (savedReadScope saved))
  | subscript recv idx =>
    simp only [AssignmentPattern.code, stageIndexedWrite, directStages, loweredStages]
    apply eval_scope_exact
    exact seq_agrees (stage (.atom (.bound visible)) (argumentSlot 0) start)
      (seq_agrees (stage recv (argumentSlot 1) start)
        (seq_agrees (stage idx (argumentSlot 2) start) (fun _ _ => rfl)))
  | @sequence children admitted =>
    simp only [AssignmentPattern.code]
    apply temporary_scope_exact
    exact seq (bind_saved_exact _ saved) (pattern_children_exact program available children admitted depth 0 start)
termination_by sizeOf pattern
decreasing_by simp_wf <;> omega

private theorem pattern_children_exact (program : Program) (available : List DeclarationId)
    (children : List AssignmentPattern) (admitted : ∀ child ∈ children, child.Admitted) (depth index start : Nat) :
    Exact program available (AssignmentPattern.childCode directStages.plain depth index children)
      (AssignmentPattern.childCode (loweredStages start).plain depth index children) := by
  cases remaining : children with
  | nil =>
    simp only [AssignmentPattern.childCode]
    intro state _
    refine ⟨rfl, ?_⟩
    rw [denoteBody]
    rfl
  | cons first rest =>
    simp only [AssignmentPattern.childCode]
    exact seq (pattern_exact program available first (admitted first (by rw [remaining]; simp))
      (patternSlot depth index) (depth + 1) (patternSlot_visible depth index) start)
      (pattern_children_exact program available rest
        (fun child member => admitted child (by rw [remaining]; exact List.mem_cons_of_mem _ member))
        depth (index + 1) start)
termination_by sizeOf children
decreasing_by all_goals (simp_wf; rw [remaining]; simp_wf <;> omega)
end

theorem assign_pattern_exact (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (rhs : Expression) (targetAdmitted : pattern.Admitted)
    (rhsAdmitted : rhs.Admitted) (state : State) (free : ScratchFree state) (start : Nat) :
    denoteBody program available (assignPatternCode pattern rhs (loweredStages start)) state =
      denoteBody program available (assignPatternCode pattern rhs directStages) state :=
  ((temporary_scope_exact [patternSlot 0 0]
    (seq (expression_exact program available rhs rhsAdmitted (patternSlot 0 0) start)
      (pattern_exact program available pattern targetAdmitted (patternSlot 0 0) 1 (patternSlot_visible 0 0) start)))
    state free).1.symm

theorem assign_pattern_phases (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (rhs : Expression) (stages : ExpressionStages) (state : State) :
    denoteBody program available (assignPatternCode pattern rhs stages) state =
      restoreTemporaryBindings [patternSlot 0 0] state
        (Outcome.resume (denoteBody program available (rhs.compile stages (patternSlot 0 0))
          (enterTemporaryBindings [patternSlot 0 0] state)) fun
          | .next => denoteBody program available (pattern.code stages.plain (patternSlot 0 0) 1)
          | signal => pure signal) := by
  rw [assignPatternCode, denoteBody]
  change restoreTemporaryBindings [patternSlot 0 0] state
    (denoteBody program available (.seq _ _) (enterTemporaryBindings _ state)) = _
  rw [sequenceDenotation] <;> rfl

theorem definition_defaults_exact (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression))
    (admitted : ∀ item ∈ defaults, item.2.Admitted) (start : Nat) :
    Exact program available (definitionWithDefaults directStages target id defaults)
      (definitionWithDefaults (loweredStages start) target id defaults) := by
  apply definition_stage_agreement
  intro item member
  exact expression_exact program available item.2 (admitted item member) (defaultSlot item.1) start

theorem definition_default_failure (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (target parameter : Binding) (id : DeclarationId) (expr : Expression)
    (rest : List (Binding × Expression)) (state failed : State) (error : Error)
    (ran : denoteBody program available (expr.compile stages (defaultSlot parameter)) state =
      .error error failed) :
    denoteBody program available (definitionWithDefaults stages target id ((parameter, expr) :: rest)) state =
      .error error (restoreCaller state failed) := by
  rw [definitionWithDefaults, closureWithStages, denoteBody]
  change completeCall state (some target)
    (denoteBody program available (.seq _ _) state) = _
  rw [sequenceDenotation, ran]
  rfl

theorem logical_skips (program : Program) (available : List DeclarationId) (stages : ExpressionStages)
    (op : LogicalOp) (left right : Expression) (target : Binding) (state next : State)
    (value : Value) (flag : Bool)
    (ran : denoteBody program available (left.compile stages expressionSlot) state = .ok .next next)
    (saved : denote (readSaved expressionSlot) next = .ok value next)
    (tested : truth value next = .ok flag next)
    (skip : (if op = .and then flag else !flag) = false) :
    denoteBody program available ((Expression.logical op left right).compile stages target) state =
      .ok .next ((restoreCaller state next).write target value) := by
  rw [Expression.compile.eq_def stages (.logical op left right), denoteBody]
  change completeCall state (some target) (denoteBody program available (.seq _ _) state) = _
  rw [sequenceDenotation, ran]
  cases op <;> cases flag <;> simp at skip
  all_goals
    simp only [Outcome.resume]
    rw [branchDenotation, saved]
    simp only [Outcome.resume, tested, Bool.false_eq_true, ite_false, ite_true]
    rw [returnSaved, denoteBody]
    change completeCall state (some target)
      (Outcome.resume (denoteExpr program available (.atom (readSaved expressionSlot)) next)
        (fun result => pure (.returned result))) = _
    unfold denoteExpr
    rw [denoteExprWith.eq_def]
    change completeCall state (some target) (Outcome.resume (denote (readSaved expressionSlot) next)
      (fun result => pure (.returned result))) = _
    rw [saved]
    rfl

theorem conditional_selects (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (test yes no : Expression) (target : Binding) (state next : State)
    (value : Value) (flag : Bool)
    (ran : denoteBody program available (test.compile stages expressionSlot) state = .ok .next next)
    (saved : denote (readSaved expressionSlot) next = .ok value next)
    (tested : truth value next = .ok flag next) :
    denoteBody program available ((Expression.branch test yes no).compile stages target) state =
      completeCall state (some target)
        (denoteBody program available
          (.seq ((if flag then yes else no).compile stages expressionSlot) (returnSaved expressionSlot)) next) := by
  rw [Expression.compile.eq_def stages (.branch test yes no), denoteBody]
  change completeCall state (some target) (denoteBody program available (.seq _ _) state) = _
  rw [sequenceDenotation, ran]
  simp only [Outcome.resume]
  rw [branchDenotation, saved]
  simp only [Outcome.resume, tested]
  cases flag <;> rfl

theorem callee_failure (program : Program) (available : List DeclarationId) (stages : ExpressionStages)
    (callee : Silmaril.Languages.Starlark.Functions.Lowering.Expr) (arguments : List Expression)
    (target : Binding) (state stopped : State) (error : Error)
    (failed : denoteBody program available (stages.plain (argumentSlot 0) callee) state = .error error stopped) :
    denoteBody program available ((Expression.callPos callee arguments).compile stages target) state =
      .error error (restoreCaller state stopped) := by
  rw [Expression.compile.eq_def stages (.callPos callee arguments)]
  dsimp only
  unfold compileCall
  rw [denoteBody]
  change completeCall state (some target) (denoteBody program available (.seq _ _) state) = _
  rw [sequenceDenotation, failed]
  rfl

theorem call_order (program : Program) (available : List DeclarationId) (target : Binding)
    (callee : Body) (shape : ArgumentShape) (operands : List (Binding → Body)) (state : State) :
    denoteBody program available (compileCall target callee shape operands) state =
      completeCall state (some target)
        (Outcome.resume (denoteBody program available callee state) fun
          | .next => denoteBody program available
              (stageArguments 1 operands fun saved =>
                .seq (.call (some expressionSlot) (readSaved (argumentSlot 0)) (fillArguments shape saved))
                  (returnSaved expressionSlot))
          | signal => pure signal) := by
  rw [compileCall, denoteBody]
  change completeCall state (some target) (denoteBody program available (.seq _ _) state) = _
  rw [sequenceDenotation] <;> rfl

theorem call_callee_failure (program : Program) (available : List DeclarationId) (stages : ExpressionStages)
    (callee : Expression) (positional : List Expression) (keywords : List (String × Expression))
    (star starStar : Option Expression) (target : Binding) (state stopped : State) (error : Error)
    (failed : denoteBody program available (callee.compile stages (argumentSlot 0)) state = .error error stopped) :
    denoteBody program available ((Expression.call callee positional keywords star starStar).compile stages target) state =
      .error error (restoreCaller state stopped) := by
  rw [Expression.compile.eq_def stages (.call callee positional keywords star starStar), call_order, failed]
  rfl

theorem argument_order (program : Program) (available : List DeclarationId) (index : Nat)
    (first : Binding → Body) (rest : List (Binding → Body))
    (dispatch : List Silmaril.Languages.Starlark.Lists.Expr → Body) (state : State) :
    denoteBody program available (stageArguments index (first :: rest) dispatch) state =
      Outcome.resume (denoteBody program available (first (argumentSlot index)) state) fun
      | .next => denoteBody program available
          (stageArguments (index + 1) rest fun saved => dispatch (readSaved (argumentSlot index) :: saved))
      | signal => pure signal :=
  sequenceDenotation _ _ _ _ _

private theorem sequenceMeaning (program : Program) (available : List DeclarationId)
    (first rest : Body) :
    denoteBody program available (.seq first rest) = fun state =>
      Outcome.resume (denoteBody program available first state) fun
      | .next => denoteBody program available rest
      | signal => pure signal :=
  funext (sequenceDenotation program available first rest)

private theorem definition_stages_order (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (defaults : List (Binding × Expression)) (finish : Body) :
    let eval := denoteBody program available
    eval (defaults.foldr (fun (parameter, expr) rest => .seq (expr.compile stages (defaultSlot parameter)) rest)
      finish) =
      defaults.foldr (fun (parameter, expr) rest state =>
        Outcome.resume (eval (expr.compile stages (defaultSlot parameter)) state) fun
        | .next => rest
        | signal => pure signal) (eval finish) := by
  induction defaults with
  | nil => rfl
  | cons item rest ih =>
    cases item
    simp only [List.foldr_cons, sequenceMeaning, ih]

theorem definition_defaults_order (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression))
    (stages : ExpressionStages) (state : State) :
    let eval := denoteBody program available
    let install := eval (.seq (.define expressionSlot id) (returnSaved expressionSlot))
    let step := fun (item : Binding × Expression) (rest : Meaning Flow) input =>
      Outcome.resume (eval (item.2.compile stages (defaultSlot item.1)) input) fun
      | .next => rest
      | signal => pure signal
    eval (definitionWithDefaults stages target id defaults) state =
      completeCall state (some target) ((defaults.foldr step install) state) := by
  dsimp only
  rw [definitionWithDefaults, closureWithStages, denoteBody.eq_def program available (.assignScoped target [] _)]
  change completeCall state (some target) (denoteBody program available _ state) = _
  rw [definition_stages_order] <;> rfl

private theorem definition_prefix_then (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (earlier : List (Binding × Expression)) (tail : Body) (state : State) :
    let eval := denoteBody program available
    let code := earlier.foldr (fun (parameter, expr) rest => .seq (expr.compile stages (defaultSlot parameter)) rest)
    eval (code tail) state = Outcome.resume (eval (code (.total (.atomic .pass))) state) fun
      | .next => eval tail
      | signal => pure signal := by
  induction earlier generalizing state with
  | nil =>
    change denoteBody program available tail state =
      Outcome.resume (denoteBody program available (.total (.atomic .pass)) state) _
    rw [denoteBody.eq_def program available (.total (.atomic .pass))] <;> rfl
  | cons item rest ih =>
    obtain ⟨parameter, expr⟩ := item
    simp only [List.foldr_cons, sequenceDenotation]
    cases fell : denoteBody program available (expr.compile stages (defaultSlot parameter)) state with
    | error => rfl
    | ok flow ready => cases flow <;> simp [Outcome.resume, ih, pure, EStateM.pure]

theorem definition_default_failure_after (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (target parameter : Binding) (id : DeclarationId) (expr : Expression)
    (earlier remaining : List (Binding × Expression)) (state ready failed : State) (error : Error)
    (reached : denoteBody program available (earlier.foldr
      (fun (param, value) rest => .seq (value.compile stages (defaultSlot param)) rest)
      (.total (.atomic .pass))) state = .ok .next ready)
    (fault : denoteBody program available (expr.compile stages (defaultSlot parameter)) ready = .error error failed) :
    denoteBody program available (definitionWithDefaults stages target id (earlier ++ (parameter, expr) :: remaining)) state =
      .error error (restoreCaller state failed) := by
  rw [definitionWithDefaults, closureWithStages, denoteBody.eq_def program available (.assignScoped target [] _)]
  change completeCall state (some target) (denoteBody program available _ state) = _
  rw [List.foldr_append, definition_prefix_then, reached]
  change completeCall state (some target) (denoteBody program available (.seq _ _) ready) = _
  rw [sequenceDenotation, fault]
  rfl

private theorem failed_completion_keeps_bindings (caller : State) (target : Binding) (inner : Outcome Flow)
    (error : Error) (reached : State)
    (failed : completeCall caller (some target) inner = .error error reached) :
    reached.slots = caller.slots ∧ reached.bindings = caller.bindings := by
  cases inner with
  | ok => simp [completeCall, writeCallResult] at failed
  | error =>
    simp only [completeCall, EStateM.Result.error.injEq] at failed
    rw [← failed.2]
    exact ⟨rfl, rfl⟩

theorem failed_definition_keeps_bindings (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression))
    (stages : ExpressionStages) (state reached : State) (error : Error)
    (failed : denoteBody program available (definitionWithDefaults stages target id defaults) state =
      .error error reached) :
    reached.slots = state.slots ∧ reached.bindings = state.bindings := by
  rw [definition_defaults_order] at failed
  exact failed_completion_keeps_bindings state target _ error reached failed

theorem augment_index_order (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (receiver subscript rhs : Expression) (stages : ExpressionStages) (state : State) :
    let eval := denoteBody program available
    let next := fun stage rest input => Outcome.resume (eval stage input) fun
      | .next => rest
      | signal => pure signal
    eval (augmentIndexCode op receiver subscript rhs stages) state =
      completeCall state none
        (next (receiver.compile stages (argumentSlot 0))
          (next (subscript.compile stages (argumentSlot 1))
            (next readIndexForAugment
              (next (rhs.compile stages (argumentSlot 3)) (eval (finishStagedIndex op))))) state) := by
  dsimp only
  rw [augmentIndexCode, stageIndexAugment, denoteBody]
  change completeCall state none (denoteBody program available (.seq _ _) state) = _
  simp only [sequenceMeaning] <;> rfl

theorem compileCall_keeps_saved (program : Program) (available : List DeclarationId)
    (dest saved : Binding) (callee : Body) (shape : ArgumentShape) (operands : List (Binding → Body))
    (state reached : State) (signal : Flow) (other : saved ≠ dest) (unowned : state.slots dest = none)
    (done : denoteBody program available (compileCall dest callee shape operands) state = .ok signal reached) :
    reached.slots = state.slots ∧ reached.bindings saved = state.bindings saved := by
  have frame (out : Outcome Flow) (completed : completeCall state (some dest) out = .ok signal reached) :
      reached.slots = state.slots ∧ reached.bindings saved = state.bindings saved := by
    cases out with
    | error => cases completed
    | ok flow next =>
      simp only [completeCall, writeCallResult, Option.elim, restoreCaller, State.write, unowned] at completed
      cases completed
      exact ⟨rfl, by simp [other]⟩
  apply frame
  simpa only [compileCall, denoteBody, List.foldl_nil] using done

theorem augment_index_rhs_handoff (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (receiver subscript rhs : Expression) (stages : ExpressionStages)
    (state selected indexed loaded : State)
    (recv : denoteBody program available (receiver.compile stages (argumentSlot 0)) state = .ok .next selected)
    (key : denoteBody program available (subscript.compile stages (argumentSlot 1)) selected = .ok .next indexed)
    (old : denoteBody program available readIndexForAugment indexed = .ok .next loaded) :
    denoteBody program available (augmentIndexCode op receiver subscript rhs stages) state =
      completeCall state none (Outcome.resume (denoteBody program available (rhs.compile stages (argumentSlot 3)) loaded) fun
        | .next => finishSavedIndexAugment op (argumentSlot 0) (argumentSlot 1) (argumentSlot 2) (argumentSlot 3)
        | signal => pure signal) := by
  rw [augment_index_order]
  simp only [recv, key, old, Outcome.resume, finishStagedIndex]
  cases denoteBody program available (rhs.compile stages (argumentSlot 3)) loaded with
  | error => rfl
  | ok flow reached =>
    cases flow <;> first | rfl | simp only [denoteBody]

theorem augment_name_order (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (target : Binding) (rhs : Expression) (stages : ExpressionStages) (state : State) :
    let eval := denoteBody program available
    let next := fun stage rest input => Outcome.resume (eval stage input) fun
      | .next => rest
      | signal => pure signal
    eval (augmentNameCode op target rhs stages) state =
      completeCall state (some target)
        (next (.assignExpr (argumentSlot 0) (.atom (readSaved target)))
          (next (rhs.compile stages (argumentSlot 1))
            (next (augmentSaved op (argumentSlot 0) (argumentSlot 1)) (eval (returnSaved (argumentSlot 0))))) state) := by
  dsimp only
  rw [augmentNameCode, stageNameAugment, denoteBody.eq_def program available (.assignScoped target [] _)]
  change completeCall state (some target) (denoteBody program available (.seq _ _) state) = _
  simp only [sequenceMeaning] <;> rfl

theorem set_index_order (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (stages : ExpressionStages) (state : State) :
    let eval := denoteBody program available
    let saved := fun index => Silmaril.Languages.Starlark.Functions.Lowering.Expr.atom (readSaved (argumentSlot index))
    eval (setIndexCode receiver subscript rhs stages) state =
      completeCall state none (Outcome.resume (eval (rhs.compile stages (argumentSlot 0)) state) fun
        | .next => fun afterRhs => Outcome.resume (eval (receiver.compile stages (argumentSlot 1)) afterRhs) fun
          | .next => fun afterReceiver =>
            Outcome.resume (eval (subscript.compile stages (argumentSlot 2)) afterReceiver) fun
              | .next => eval (.setIndexExpr (saved 1) (saved 2) (saved 0))
              | signal => pure signal
          | signal => pure signal
        | signal => pure signal) := by
  dsimp only
  rw [setIndexCode, stageIndexedWrite, denoteBody]
  change completeCall state none (denoteBody program available (.seq _ _) state) = _
  simp only [sequenceMeaning] <;> rfl

theorem display_entry_order (program : Program) (available : List DeclarationId)
    (key value : Binding → Body) (rest : Body) (state : State) :
    denoteBody program available (stageDisplayEntry key value rest) state =
      Outcome.resume (denoteBody program available (key (argumentSlot 0)) state) fun
        | .next => fun next =>
          Outcome.resume (denoteBody program available (value (argumentSlot 1)) next) fun
            | .next => fun next =>
              Outcome.resume (denoteBody program available
                (.insertDictEntry expressionSlot (argumentSlot 0) (argumentSlot 1)) next) fun
                | .next => denoteBody program available rest
                | signal => pure signal
            | signal => pure signal
        | signal => pure signal := by
  simp only [stageDisplayEntry, sequenceMeaning] <;> rfl

theorem pair_order (program : Program) (available : List DeclarationId)
    (target : Binding) (operation : Code Value → Code Value → Code Value)
    (left right : Binding → Body) (state : State) :
    denoteBody program available (compilePair target operation left right) state =
      completeCall state (some target)
        (Outcome.resume (denoteBody program available (left (argumentSlot 0)) state) fun
          | .next => fun next =>
            Outcome.resume (denoteBody program available (right (argumentSlot 1)) next) fun
              | .next => denoteBody program available (.returnExpr
                  (.atom (operation (readSaved (argumentSlot 0)) (readSaved (argumentSlot 1)))))
              | signal => pure signal
          | signal => pure signal) := by
  rw [compilePair, denoteBody]
  change completeCall state (some target) (denoteBody program available (.seq _ _) state) = _
  simp only [sequenceMeaning] <;> rfl

theorem negate_order (program : Program) (available : List DeclarationId)
    (target : Binding) (operand : Binding → Body) (state : State) :
    let eval := denoteBody program available
    eval (compileNegate target operand) state =
      completeCall state (some target)
        (Outcome.resume (eval (operand expressionSlot) state) fun
          | .next => eval (.branch (readSaved expressionSlot)
              (.returnExpr (.atom (.scalar (.bool false)))) (.returnExpr (.atom (.scalar (.bool true)))))
          | signal => pure signal) := by
  dsimp only
  rw [compileNegate, denoteBody]
  change completeCall state (some target) (denoteBody program available (.seq _ _) state) = _
  rw [sequenceDenotation] <;> rfl

theorem control_order (program : Program) (available : List DeclarationId)
    (operand : Binding → Body) (consume : Code Value → Body) (state : State) :
    let eval := denoteBody program available
    let saved := [expressionSlot]
    eval (compileControl operand consume) state =
      restoreTemporaryBindings saved state
        (Outcome.resume (eval (operand expressionSlot) (enterTemporaryBindings saved state)) fun
          | .next => eval (consume (readSaved expressionSlot))
          | signal => pure signal) := by
  dsimp only
  rw [compileControl, denoteBody]
  change restoreTemporaryBindings [expressionSlot] state (denoteBody program available (.seq _ _) _) = _
  rw [sequenceDenotation] <;> rfl

theorem slice_order (program : Program) (available : List DeclarationId)
    (target : Binding) (receiver start stop stride : Binding → Body) (state : State) :
    let saved := [0, 1, 2, 3].map fun index => readSaved (argumentSlot index)
    let readback := denoteBody program available (.returnExpr (.atom (.slice (operandList saved))))
    let stages := [receiver (argumentSlot 0), start (argumentSlot 1),
      stop (argumentSlot 2), stride (argumentSlot 3)].map (denoteBody program available)
    let execute := stages.foldr (fun operand rest next => Outcome.resume (operand next) fun
      | .next => rest
      | signal => pure signal) readback
    denoteBody program available (compileSequence target (.slice ∘ operandList) [receiver, start, stop, stride]) state =
      completeCall state (some target) (execute state) := by
  dsimp only
  rw [compileSequence, denoteBody]
  change completeCall state (some target) (denoteBody program available (stageArguments 0 _ _) state) = _
  simp only [stageArguments, sequenceMeaning, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] <;> rfl

theorem generator_order (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (iterable : Silmaril.Languages.Starlark.Lists.Expr)
    (rest : Body) (state : State) :
    let bind := pattern.code Body.assignExpr generatorItem 1
    let afterBind := fun next => Outcome.resume (denoteBody program available bind next) fun
      | .next => denoteBody program available rest
      | signal => pure signal
    denoteBody program available (.forIn (.name generatorItem) iterable (.seq bind rest)) state =
      denoteForIn (.name generatorItem) afterBind (denote iterable state) := by
  dsimp only
  rw [denoteBody.eq_def program available (.forIn _ _ _)]
  change denoteForIn _ (denoteBody program available (.seq _ _)) _ = _
  rw [sequenceMeaning] <;> rfl

theorem generator_bind_failure (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (iterable : Silmaril.Languages.Starlark.Lists.Expr) (rest : Body)
    (state ready entered stopped : State) (value item : Value) (guard : Option Address)
    (cursor tail : SequentialCursor) (error : Error)
    (evaluated : denote iterable state = .ok value ready)
    (acquired : acquireForIn value ready = .ok (guard, cursor) entered)
    (advanced : cursor.advance = some (item, tail))
    (failed : denoteBody program available (pattern.code Body.assignExpr generatorItem 1)
      ((enterIterator entered guard).write generatorItem item) = .error error stopped) :
    denoteBody program available
        (.forIn (.name generatorItem) iterable (.seq (pattern.code Body.assignExpr generatorItem 1) rest)) state =
      .error error { stopped with iterators := entered.iterators } := by
  rw [generator_order]
  simp only [denoteForIn, evaluated, Outcome.resume, acquired]
  let bindThen : Meaning Flow := fun next =>
    Outcome.resume (denoteBody program available (pattern.code Body.assignExpr generatorItem 1) next) fun
      | .next => denoteBody program available rest
      | signal => pure signal
  change restoreIterators entered.iterators
    (denoteCursor (.name generatorItem) bindThen cursor (enterIterator entered guard)) = _
  rw [denoteCursor.eq_def, advanced]
  simp [bindThen, bindTarget, Outcome.resume, pure, failed, restoreIterators]

theorem mixed_for_order (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (iterable : Expression) (body : Body) (state : State) :
    let eval := denoteBody program available
    let saved := [expressionSlot]
    let item := [generatorItem]
    let step := eval (bindGeneratorItem pattern body)
    eval (forInPatternCode pattern iterable body) state =
      restoreTemporaryBindings saved state
        (Outcome.resume (eval (iterable.body expressionSlot) (enterTemporaryBindings saved state)) fun
          | .next => fun next => restoreTemporaryBindings item next
            (denoteForIn (.name generatorItem) step
              (denote (readSaved expressionSlot) (enterTemporaryBindings item next)))
          | signal => pure signal) := by
  dsimp only
  rw [forInPatternCode, control_order]
  congr 1
  congr 1
  funext flow next
  cases flow <;> try rfl
  change denoteBody program available (.withTemporaryBindings [generatorItem]
    (.forIn (.name generatorItem) (readSaved expressionSlot) (bindGeneratorItem pattern body))) next = _
  rw [denoteBody.eq_def program available (.withTemporaryBindings _ _)]
  change restoreTemporaryBindings _ _ (denoteBody program available (.forIn _ _ _) _) = _
  rw [denoteBody.eq_def program available (.forIn _ _ _)] <;> rfl

theorem mixed_for_iterators (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (iterable : Expression) (body : Body) (state : State) :
    (finishState (denoteBody program available (forInPatternCode pattern iterable body) state)).iterators =
      (finishState (denoteBody program available (iterable.body expressionSlot)
        (enterTemporaryBindings [expressionSlot] state))).iterators := by
  have keeps (initial : State) (names : List Binding) (out : Outcome Flow) :
      (finishState (restoreTemporaryBindings names initial out)).iterators = (finishState out).iterators := by
    cases out <;> rfl
  rw [mixed_for_order, keeps]
  cases ran : denoteBody program available (iterable.body expressionSlot)
      (enterTemporaryBindings [expressionSlot] state) with
  | error => rfl
  | ok flow next =>
    cases flow with
    | next =>
      simp only [Outcome.resume, keeps]
      let step : Meaning Flow := denoteBody program available (bindGeneratorItem pattern body)
      let input := enterTemporaryBindings [generatorItem] next
      refine (iterators_denoteForIn (.name generatorItem) step (denote (readSaved expressionSlot) input)).trans ?_
      change (finishState (input.read (.bound expressionSlot))).iterators = _
      simp only [State.read]
      cases input.bindingValue expressionSlot <;> rfl
    | breakLoop | continueLoop | returned => rfl

theorem mixed_for_cursor_step (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (body : Body) (cursor tail : SequentialCursor) (state : State) (item : Value)
    (advanced : cursor.advance = some (item, tail)) :
    let step := denoteBody program available (bindGeneratorItem pattern body)
    denoteCursor (.name generatorItem) step cursor state =
      match step (state.write generatorItem item) with
      | .ok .next next | .ok .continueLoop next => denoteCursor (.name generatorItem) step tail next
      | .ok .breakLoop next => .ok .next next
      | .ok (.returned value) next => .ok (.returned value) next
      | .error error next => .error error next := by
  let step : Meaning Flow := denoteBody program available (bindGeneratorItem pattern body)
  change denoteCursor (.name generatorItem) step cursor state =
    match step (state.write generatorItem item) with
    | .ok .next next | .ok .continueLoop next => denoteCursor (.name generatorItem) step tail next
    | .ok .breakLoop next => .ok .next next
    | .ok (.returned value) next => .ok (.returned value) next
    | .error error next => .error error next
  rw [denoteCursor.eq_def, advanced]
  simp only [bindTarget, Outcome.resume]
  cases step (state.write generatorItem item) with
  | error => rfl
  | ok flow _ => cases flow <;> rfl

theorem scoped_order (program : Program) (available : List DeclarationId)
    (target : Binding) (privateSlots locals : List Binding) (first : LoopTarget)
    (initial iterable rest : Body) (state : State) :
    let eval := denoteBody program available
    let entered := (resultSlot :: operandSlot :: privateSlots).foldl State.allocateSlot state
    let loop := Body.seq (.forIn first (.read (.bound operandSlot)) rest) returnResult
    eval (compileScopedWith target privateSlots locals first initial iterable rest) state =
      completeCall state (some target) (Outcome.resume (eval initial entered) fun
        | .next => fun ready => Outcome.resume (eval iterable ready) fun
          | .next => fun iterated =>
            Outcome.resume (completeCall iterated (some resultSlot)
              (eval loop (locals.foldl State.allocateSlot iterated))) fun
              | .next => eval returnResult
              | signal => pure signal
          | signal => pure signal
        | signal => pure signal) := by
  dsimp only
  rw [compileScopedWith, denoteBody]
  change completeCall state (some target) (denoteBody program available (.seq _ _)
    ((resultSlot :: operandSlot :: privateSlots).foldl State.allocateSlot state)) = _
  have enter (next : State) :
      denoteBody program available (.assignScoped resultSlot locals
        (.seq (.forIn first (.read (.bound operandSlot)) rest) returnResult)) next =
      completeCall next (some resultSlot) (denoteBody program available
        (.seq (.forIn first (.read (.bound operandSlot)) rest) returnResult)
        (locals.foldl State.allocateSlot next)) := by rw [denoteBody.eq_def]
  simp only [sequenceMeaning, enter] <;> rfl

theorem first_iterable_failure (program : Program) (available : List DeclarationId)
    (target : Binding) (privateSlots locals : List Binding) (first : LoopTarget)
    (initial iterable rest : Body) (state ready stopped : State) (error : Error)
    (allocated : denoteBody program available initial
      ((resultSlot :: operandSlot :: privateSlots).foldl State.allocateSlot state) = .ok .next ready)
    (failed : denoteBody program available iterable ready = .error error stopped) :
    denoteBody program available (compileScopedWith target privateSlots locals first initial iterable rest) state =
      .error error (restoreCaller state stopped) := by
  rw [compileScopedWith, denoteBody]
  change completeCall state (some target) (denoteBody program available (.seq _ _)
    ((resultSlot :: operandSlot :: privateSlots).foldl State.allocateSlot state)) = _
  rw [sequenceDenotation, allocated]
  change completeCall state (some target) (denoteBody program available (.seq _ _) ready) = _
  rw [sequenceDenotation, failed]
  rfl

theorem dict_yield_order (program : Program) (available : List DeclarationId)
    (key value : Body) (state : State) :
    denoteBody program available (putYield key value) state =
      Outcome.resume (denoteBody program available key state) fun
        | .next => fun next =>
          Outcome.resume (denoteBody program available value next) fun
            | .next => denoteBody program available putResult
            | signal => pure signal
        | signal => pure signal := by
  simp only [putYield, sequenceMeaning] <;> rfl

end Silmaril.Proofs.Languages.Starlark.Functions.Comprehensions
