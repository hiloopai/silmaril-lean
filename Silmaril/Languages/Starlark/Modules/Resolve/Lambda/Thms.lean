module

public import Silmaril.Languages.Starlark.Modules.Resolve.Lambda.Defs
public import Silmaril.Languages.Starlark.Functions.Closure.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms
import Silmaril.Proofs.Languages.Starlark.Modules.Resolve.Lambda

public section

namespace Silmaril.Languages.Starlark.Modules.Resolve

open Functions Lists Lists.Iteration
open Functions.Lowering.Resolve (Context)

open Silmaril.Proofs.Languages.Starlark.Modules.Resolve.Lambda (links_iff parameter_resolves_local
  through_two_headers forwards_address default_and_capture_at_site returned_child_iff returned_child_defaultError
  staged_lambda_return closure_ignores_body default_and_owned_capture)
local notation "Expr" => Comprehensions.Expression

/-- Linking a lambda adds one anonymous declaration after its body declarations
and returns its index. A header or body error yields no declaration. -/
theorem linksLambda_iff (parent : Context) (header : LambdaSignature) (body : CompExpr)
    (program : Program) (out : Except Resolve.Error ((Expr × List Binding) × Program)) :
    LinksLambda parent header (fun inner => elaborateAssignmentRhs inner body) program out ↔
      elaborateAssignmentRhs parent (.lambda header body) program = out :=
  links_iff parent header body program out

/-- A formal shadows outer bindings and predeclared names in the body, but
its own default is resolved in the defining context by `resolveLambdaHeader`. -/
theorem lambdaParameter_resolvesLocal (parent : Context) (header : LambdaSignature) (name : String)
    (legal : name.toList.head? ≠ some '$') (formal : name ∈ header.source.parameterNames) :
    Lowering.Resolve.resolveReadValue (lambdaContext parent header) name =
      .ok (.atom (.read (.bound (fileSlot name))), some (fileSlot name)) :=
  parameter_resolves_local parent header name legal formal

/-- The parent gets every default operand read, but only the free body reads.
An owned local body read does not escape across its own declaration. -/
theorem finishLambda_reads_iff (header : LambdaSignature) (signature : Signature)
    (defaultReads reads : List Binding) (body : Expr) (binding : Binding) :
    binding ∈ (finishLambda header signature defaultReads body reads).2 ↔
      binding ∈ defaultReads ∨ binding ∈ reads ∧
        (binding.scope = .global ∨ binding.name ∉ header.source.parameterNames) :=
  Silmaril.Proofs.Languages.Starlark.Modules.Resolve.Lambda.finishLambda_reads_iff header signature defaultReads reads body binding

/-- A descendant's free body read or default read is forwarded through a
lambda that does not own the binding, even with no direct read of its own. -/
theorem forwardsThroughLambda (child mid : LambdaSignature) (childSig midSig : Signature)
    (childBody midBody : Expr) (childDefaults midDefaults childReads : List Binding) (binding : Binding)
    (needed : binding ∈ childDefaults ∨ binding ∈ childReads ∧
      (binding.scope = .global ∨ binding.name ∉ child.source.parameterNames))
    (notOwned : binding.scope = .global ∨ binding.name ∉ mid.source.parameterNames) :
    binding ∈ (finishLambda mid midSig midDefaults midBody
      (finishLambda child childSig childDefaults childBody childReads).2).2 :=
  through_two_headers child mid childSig midSig childBody midBody childDefaults midDefaults childReads binding
    needed notOwned

/-- A descendant receives the intermediate activation's captured address, not
a snapshot or a new parameter cell. -/
theorem forwardsLambdaAddress (state : State) (decl : Declaration)
    (captures : List Lists.Capture) (entry : Lists.Capture) (args : List (Binding × Lists.Value))
    (found : captures.find? (fun other => other.binding == entry.binding) = some entry)
    (notOwned : entry.binding ∉ decl.signature.slots ++ decl.locals) :
    captureName (activate state decl captures args) ⟨entry.binding, entry.binding⟩ = .ok entry :=
  forwards_address state decl captures entry args found notOwned

/-- At the child creation site a one-read default saves the value read then,
while the body capture preserves the shared cell address. Later rebindings
are observed through the address (`Capture.read_after_rebind`), not the saved
argument field. -/
theorem lambdaDefaultAndCaptureAtSite (program : Program) (available : List DeclarationId) (id : DeclarationId)
    (decl : Declaration) (state : State) (binding param : Binding) (address : Address)
    (localCell : Bool) (saved : Lists.Value)
    (found : program[id]? = some decl) (free : decl.free = [⟨binding, binding⟩])
    (formal : decl.signature.defaulted = [(param, .atom (.read (.bound binding)))])
    (slot : state.slots binding = some (.captured address localCell))
    (read : state.bindingValue binding = .ok saved) :
    ExecExprs program available state (defaultOperands program id) (.ok [saved] state) ∧
      CreatesClosure program id [saved] state (.ok (.function state.heap.size) { state with
        heap := state.heap.push ⟨.function ⟨id, [⟨binding, address, localCell⟩], [(param, saved)]⟩, false⟩ }) :=
  default_and_capture_at_site program available id decl state binding param address localCell saved
    found free formal slot read

/-- For a yielded lambda with a one-read default, creation saves the item
now while keeping the generator's address for later body reads. Subsequent
`reusedGenerator_write` transitions update the address, not this default. -/
theorem lambdaDefaultAndOwnedCaptureAtSite (program : Program) (available : List DeclarationId) (id : DeclarationId)
    (decl : Declaration) (state : State) (binding param : Binding) (address : Address) (saved : Lists.Value)
    (found : program[id]? = some decl) (free : decl.free = [⟨binding, binding⟩])
    (formal : decl.signature.defaulted = [(param, .atom (.read (.bound binding)))])
    (slot : state.slots binding = some (.owned address)) (read : state.bindingValue binding = .ok saved) :
    ExecExprs program available state (defaultOperands program id) (.ok [saved] state) ∧
      CreatesClosure program id [saved] state (.ok (.function state.heap.size) { state with
        heap := state.heap.push ⟨.function ⟨id, [⟨binding, address, binding.scope == .local⟩], [(param, saved)]⟩, false⟩ }) :=
  default_and_owned_capture program available id decl state binding param address saved found free formal slot read

/-- A nested return follows the exact closure-expression outcome, and a
failed creation never reaches the return operand. -/
theorem returnedLambda_iff (program : Program) (available : List DeclarationId)
    (id : DeclarationId) (state : State) (out : Outcome Flow) :
    Exec program available state ((.closure id : Expr).returnCode Comprehensions.directStages) out ↔
      Outcome.resume (denoteBody program available ((.closure id : Expr).body Comprehensions.expressionSlot) state)
        (fun flow => match flow with
          | .next => denoteBody program available (Comprehensions.returnSaved Comprehensions.expressionSlot)
          | signal => pure signal) = out :=
  returned_child_iff program available id state out

/-- An inner default failing, including through call cutoff, keeps its reached
state with the outer caller's scratch bindings restored. -/
theorem returnedLambda_defaultError (program : Program) (available : List DeclarationId)
    (id : DeclarationId) (state reached : State) (error : Lists.Error)
    (failed : ExecExprs program available state (defaultOperands program id) (.error error reached)) :
    Exec program available state ((.closure id : Expr).returnCode Comprehensions.directStages)
      (.error error (restoreCaller state reached)) :=
  returned_child_defaultError program available id state reached error failed

/-- Linking a staged lambda expression stores its existing return code in the
anonymous declaration, not a computation to execute at the creation site. -/
theorem finishLambda_stagedReturn (header : LambdaSignature) (signature : Signature)
    (defaults reads : List Binding) (body : Expr) (staged : ∀ expr, body ≠ .plain expr) :
    (finishLambda header signature defaults body reads).1.body = body.returnCode Comprehensions.directStages :=
  staged_lambda_return header signature defaults reads body staged

/-- An operational run of the activated lambda body matches the existing
staged-return denotation, including its exact fault state. -/
theorem execStagedLambdaReturn_iff (header : LambdaSignature) (signature : Signature)
    (defaults reads : List Binding) (body : Expr) (staged : ∀ expr, body ≠ .plain expr)
    (program : Program) (available : List DeclarationId) (state : State) (out : Outcome Flow) :
    Exec program available state (finishLambda header signature defaults body reads).1.body out ↔
      Outcome.resume (denoteBody program available (body.body Comprehensions.expressionSlot) state)
        (fun flow => match flow with
          | .next => denoteBody program available (Comprehensions.returnSaved Comprehensions.expressionSlot)
          | signal => pure signal) = out := by
  rw [finishLambda_stagedReturn header signature defaults reads body staged]
  exact body.exec_return_iff_denoteOrder program available state out

/-- A first-iterable, clause or head fault never reaches the return suffix.
The expression's reached state is the body's error state, before the ordinary
call boundary restores its caller. -/
theorem execStagedLambdaReturn_error (header : LambdaSignature) (signature : Signature)
    (defaults reads : List Binding) (body : Expr) (staged : ∀ expr, body ≠ .plain expr)
    (program : Program) (available : List DeclarationId) (state stopped : State) (error : Lists.Error)
    (failed : denoteBody program available (body.body Comprehensions.expressionSlot) state = .error error stopped) :
    Exec program available state (finishLambda header signature defaults body reads).1.body (.error error stopped) := by
  apply (execStagedLambdaReturn_iff header signature defaults reads body staged program available state _).mpr
  rw [failed]
  rfl

/-- After reaching the end of the defaults, creation uses the signature and
live captures but does not inspect or evaluate the declaration's body. -/
theorem createClosure_ignoresBody (program other : Program) (id : DeclarationId) (decl : Declaration)
    (body : Functions.Body) (defaults : List Lists.Value) (state : State)
    (found : program[id]? = some decl) (foundOther : other[id]? = some { decl with body := body }) :
    createClosure program id defaults state = createClosure other id defaults state :=
  closure_ignores_body program other id decl body defaults state found foundOther

end Silmaril.Languages.Starlark.Modules.Resolve
