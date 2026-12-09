module

public import Silmaril.Languages.Starlark.Functions.Defs

public section

namespace Silmaril.Languages.Starlark.Functions

open Lists

/-- Independent allocation judgment after the defaults have finished. The
heap grows by a closure on success; allocation itself changes no binding. -/
inductive CreatesClosure (program : Program) (id : DeclarationId) (defaults : List Lists.Value)
    (state : State) : Outcome Lists.Value → Prop where
  | missing : program[id]? = none →
      CreatesClosure program id defaults state (.error (.unknownDeclaration id) state)
  | badCapture {declaration capturesError} : program[id]? = some declaration →
      declaration.free.mapM (captureName state) = .error capturesError →
      CreatesClosure program id defaults state (.error capturesError state)
  | fresh {declaration captures} : program[id]? = some declaration →
      declaration.free.mapM (captureName state) = .ok captures →
      CreatesClosure program id defaults state
        (.ok (.function state.heap.size) { state with
          heap := state.heap.push ⟨.function ⟨id, captures,
            (declaration.signature.defaulted.map Prod.fst).zip defaults⟩, false⟩ })

end Silmaril.Languages.Starlark.Functions
