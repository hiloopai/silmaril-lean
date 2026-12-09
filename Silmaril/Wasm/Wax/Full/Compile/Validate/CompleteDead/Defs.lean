module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs

@[expose] public section

/-! # Structured code with terminators anywhere, and dead code after them

`fragD` is `fragF2` (`Decl.Defs`) plus the terminators `unreachable`, `br`, `return`,
`throw` and `throw_ref` (`termPoly`) at any position, closed under `block`, `loop`, `if`
and `try_table`. Code after a terminator is dead: the checker's operand stack there is
polymorphic and may hold bottom operands, and the declarative judgement with bottom types
(`DeclBot`) may type it with `bot`, the bottom reference type, or any value types. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

mutual
/-- `fragF1` and the terminators, closed under `block`, `loop`, `if` and `try_table`. -/
def fragD : BInstr → Bool
  | .block _ _ b | .loop _ _ b => fragDL b
  | .if _ _ t e => fragDL t && fragDL e
  | .tryTable _ _ _ b => fragDL b
  | i => fragF1 i || termPoly i

def fragDL : List BInstr → Bool
  | [] => true
  | i :: is => fragD i && fragDL is
end

/-- Only reference types are above a reference type. This holds for module contexts
(`CompleteDead.Thms`: `moduleCtx_refUp`). -/
def Ctx.RefUp (C : Ctx) : Prop := ∀ (r : RefType Nat) t, C.sub (.ref r) t = true → ∃ r', t = .ref r'

end Silmaril.Wasm.Wax.Full.Validate
