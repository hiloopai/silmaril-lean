module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

@[expose] public section

/-! # Reachable structured code ending in a terminator

`fragF2T` widens `fragF2` (`Decl`) by one stack-polymorphic instruction at the end of the
sequence: `unreachable`, `br`, `return`, `throw` or `throw_ref` (`termPoly`). After it the
operand stack is polymorphic, so the sequence's results are bottom operands, which the
judgement with bottom types (`BodyB`) types and `SeqT` does not need to.

The terminator may only end the sequence (no dead code after it), and the structured
instructions before it are in `fragF2` (no terminator nested inside them). -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The terminators: stack-polymorphic instructions that end a sequence here. -/
def termPoly : BInstr → Bool
  | .unreachable | .br _ | .return | .throw _ | .throwRef => true
  | _ => false

/-- `fragF2` code, optionally ending in one terminator. -/
def fragF2T : List BInstr → Bool
  | [] => true
  | [i] => fragF2 i || termPoly i
  | i :: is => fragF2 i && fragF2T is

/-- The bottom-typed condition of one function body of `m` (`CodeTyped` with `BodyB`). -/
def CodeTypedB (m : Module) (cd : Bool) (p : Code × Nat) : Prop :=
  ∃ ps rs, (moduleCtx m cd).funcType? m.functions[p.2]! = some (ps, rs) ∧
    p.1.locals.all (moduleCtx m cd).valOk = true ∧
    BodyB { moduleCtx m cd with locals := (ps ++ p.1.locals).toArray, returns := rs }
      ps.length p.1.body

end Silmaril.Wasm.Wax.Full.Validate
