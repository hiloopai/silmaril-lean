module

public import Silmaril.Languages.Starlark.Modules.Resolve.Lambda.Defs
public import Silmaril.Languages.Starlark.Modules.Resolve.Capture.Thms
public import Silmaril.Languages.Starlark.Functions.Closure.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms
import all Silmaril.Languages.Starlark.Modules.Resolve.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Modules.Resolve.Lambda

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Modules.Resolve
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering.Resolve (Context)
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

local notation "Expr" => Comprehensions.Expression

theorem links_iff (parent : Context) (header : LambdaSignature) (body : CompExpr)
    (program : Program) (out : Except Modules.Resolve.Error ((Expr × List Binding) × Program)) :
    LinksLambda parent header (fun inner => elaborateAssignmentRhs inner body) program out ↔
      elaborateAssignmentRhs parent (.lambda header body) program = out := by
  rw [elaborateAssignmentRhs_lambda]
  constructor
  · intro h
    cases h <;> simp [compileLambdaWith, *, bind, pure, Except.bind, Except.pure]
  · rintro rfl
    cases hd : resolveLambdaHeader parent header with
    | error error => simpa [compileLambdaWith, hd, bind, Except.bind] using
        (LinksLambda.defaultError (compile := fun inner => elaborateAssignmentRhs inner body) (program := program) hd)
    | ok pair =>
      obtain ⟨signature, reads⟩ := pair
      cases child : elaborateAssignmentRhs (lambdaContext parent header) body program with
      | error error => simpa [compileLambdaWith, hd, child, bind, Except.bind] using (LinksLambda.bodyError hd child)
      | ok result =>
        obtain ⟨⟨value, bodyReads⟩, linked⟩ := result
        simpa [compileLambdaWith, hd, child, bind, pure, Except.bind, Except.pure] using (LinksLambda.append hd child)

theorem finishLambda_reads_iff (header : LambdaSignature) (signature : Signature)
    (defaultReads reads : List Binding) (body : Expr) (binding : Binding) :
    binding ∈ (finishLambda header signature defaultReads body reads).2 ↔
      binding ∈ defaultReads ∨ binding ∈ reads ∧
        (binding.scope = .global ∨ binding.name ∉ header.source.parameterNames) := by
  change binding ∈ defaultReads ++ (captureNames header.source.parameterNames reads).map FreeName.source ↔ _
  simp [captureNames, List.mem_map, List.mem_filter, Bool.or_eq_true, and_comm]

theorem parameter_resolves_local (parent : Context) (header : LambdaSignature) (name : String)
    (legal : name.toList.head? ≠ some '$') (formal : name ∈ header.source.parameterNames) :
    Lowering.Resolve.resolveReadValue (lambdaContext parent header) name =
      .ok (.atom (.read (.bound (Modules.fileSlot name))), some (Modules.fileSlot name)) := by
  have localMember : name ∈ (lambdaContext parent header).locals := by
    simp [lambdaContext, functionLayout, formal]
  simp [Lowering.Resolve.resolveReadValue, legal, resolveName, localMember, Modules.fileSlot]

theorem through_two_headers (child mid : LambdaSignature) (childSig midSig : Signature)
    (childBody midBody : Expr) (childDefaults midDefaults childReads : List Binding) (binding : Binding)
    (needed : binding ∈ childDefaults ∨ binding ∈ childReads ∧
      (binding.scope = .global ∨ binding.name ∉ child.source.parameterNames))
    (notOwned : binding.scope = .global ∨ binding.name ∉ mid.source.parameterNames) :
    binding ∈ (finishLambda mid midSig midDefaults midBody
      (finishLambda child childSig childDefaults childBody childReads).2).2 :=
  (finishLambda_reads_iff ..).mpr (.inr ⟨(finishLambda_reads_iff ..).mpr needed, notOwned⟩)

theorem forwards_address (state : State) (decl : Declaration)
    (captures : List Lists.Capture) (entry : Lists.Capture) (args : List (Binding × Lists.Value))
    (found : captures.find? (fun other => other.binding == entry.binding) = some entry)
    (notOwned : entry.binding ∉ decl.signature.slots ++ decl.locals) :
    captureName (activate state decl captures args) ⟨entry.binding, entry.binding⟩ = .ok entry := by
  have slot := Modules.Resolve.Capture.activate_capture state decl captures entry args found notOwned
  cases entry
  simp [captureName, slot]

theorem default_and_capture (program : Program) (available : List DeclarationId) (id : DeclarationId)
    (decl : Declaration) (state : State) (binding param : Binding) (address : Address)
    (localCell : Bool) (saved : Lists.Value)
    (found : program[id]? = some decl) (free : decl.free = [⟨binding, binding⟩])
    (formal : decl.signature.defaulted = [(param, .atom (.read (.bound binding)))])
    (capture : captureName state ⟨binding, binding⟩ = .ok ⟨binding, address, localCell⟩)
    (read : state.bindingValue binding = .ok saved) :
    ExecExprs program available state (defaultOperands program id) (.ok [saved] state) ∧
      CreatesClosure program id [saved] state (.ok (.function state.heap.size) { state with
        heap := state.heap.push ⟨.function ⟨id, [⟨binding, address, localCell⟩], [(param, saved)]⟩, false⟩ }) := by
  constructor
  · simp [defaultOperands, found, formal]
    let calls : Lowering.ClosureRuns available := fun _ _ _ => False
    apply ExecExprs.evaluatesMany (calls := calls) (fun _ _ _ h => False.elim h)
    have evaluated : Lists.Eval state (.read (.bound binding)) (.ok saved state) := by
      simpa [State.read, read] using (Lists.Eval.read (s := state) (ref := .bound binding))
    exact .cons (.atom trivial evaluated) .empty
  · have installs : decl.free.mapM (captureName state) = .ok [⟨binding, address, localCell⟩] := by
      simp [free, capture, bind, Except.bind, pure, Except.pure]
    simpa [formal] using (CreatesClosure.fresh (defaults := [saved]) found installs)

theorem default_and_capture_at_site (program : Program) (available : List DeclarationId) (id : DeclarationId)
    (decl : Declaration) (state : State) (binding param : Binding) (address : Address)
    (localCell : Bool) (saved : Lists.Value)
    (found : program[id]? = some decl) (free : decl.free = [⟨binding, binding⟩])
    (formal : decl.signature.defaulted = [(param, .atom (.read (.bound binding)))])
    (slot : state.slots binding = some (.captured address localCell))
    (read : state.bindingValue binding = .ok saved) :
    ExecExprs program available state (defaultOperands program id) (.ok [saved] state) ∧
      CreatesClosure program id [saved] state (.ok (.function state.heap.size) { state with
        heap := state.heap.push ⟨.function ⟨id, [⟨binding, address, localCell⟩], [(param, saved)]⟩, false⟩ }) :=
  default_and_capture program available id decl state binding param address localCell saved found free formal
    (by simp [captureName, slot]) read

theorem default_and_owned_capture (program : Program) (available : List DeclarationId) (id : DeclarationId)
    (decl : Declaration) (state : State) (binding param : Binding) (address : Address) (saved : Lists.Value)
    (found : program[id]? = some decl) (free : decl.free = [⟨binding, binding⟩])
    (formal : decl.signature.defaulted = [(param, .atom (.read (.bound binding)))])
    (slot : state.slots binding = some (.owned address)) (read : state.bindingValue binding = .ok saved) :
    ExecExprs program available state (defaultOperands program id) (.ok [saved] state) ∧
      CreatesClosure program id [saved] state (.ok (.function state.heap.size) { state with
        heap := state.heap.push ⟨.function ⟨id, [⟨binding, address, binding.scope == .local⟩], [(param, saved)]⟩, false⟩ }) :=
  default_and_capture program available id decl state binding param address _ saved found free formal
    (by simp [captureName, slot]) read

theorem returned_child_iff (program : Program) (available : List DeclarationId)
    (id : DeclarationId) (state : State) (out : Outcome Flow) :
    Exec program available state ((.closure id : Expr).returnCode Comprehensions.directStages) out ↔
      Outcome.resume (denoteBody program available ((.closure id : Expr).body Comprehensions.expressionSlot) state)
        (fun flow => match flow with
          | .next => denoteBody program available (Comprehensions.returnSaved Comprehensions.expressionSlot)
          | signal => pure signal) = out := by
  exact (.closure id : Expr).exec_return_iff_denoteOrder program available state out

theorem staged_lambda_return (header : LambdaSignature) (signature : Signature)
    (defaults reads : List Binding) (body : Expr) (staged : ∀ expr, body ≠ .plain expr) :
    (finishLambda header signature defaults body reads).1.body = body.returnCode Comprehensions.directStages := by
  cases body <;> simp_all [finishLambda]

theorem closure_ignores_body (program other : Program) (id : DeclarationId) (decl : Declaration)
    (body : Functions.Body) (defaults : List Lists.Value) (state : State)
    (found : program[id]? = some decl) (foundOther : other[id]? = some { decl with body := body }) :
    createClosure program id defaults state = createClosure other id defaults state := by
  simp [createClosure, found, foundOther]

theorem returned_child_defaultError (program : Program) (available : List DeclarationId)
    (id : DeclarationId) (state reached : State) (error : Lists.Error)
    (failed : ExecExprs program available state (defaultOperands program id) (.error error reached)) :
    Exec program available state ((.closure id : Expr).returnCode Comprehensions.directStages)
      (.error error (restoreCaller state reached)) := by
  apply (returned_child_iff ..).mpr
  rw [closureExpression_defaultError program available Comprehensions.expressionSlot id state reached error failed]
  rfl

end Silmaril.Proofs.Languages.Starlark.Modules.Resolve.Lambda
