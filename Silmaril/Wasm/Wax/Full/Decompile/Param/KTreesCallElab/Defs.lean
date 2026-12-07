module

public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Defs

@[expose] public section

/-! # Direct-call elaboration in the `ktreesAst` profile: the vocabulary

* `kVal t` is the settled value type `⟨numType (int t), none⟩` that production elaboration gives
  an operand, a parameter or a result of width `t`. It is the type `resolveValType` returns for
  each entry of `kSig t`.
* `KCallArg d`: `d` is a parameter read, an infix operator, a call (direct, or a method call such
  as a rotation), an integer literal, a unary operator (a negated literal) or a conversion (an
  ascribed `i64` literal). These are all the argument shapes of a `KTree` call. No production
  check mode (`Config.checked`) claims them, and none is a labelled argument. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The settled value type of width `t`, with no alias. -/
abbrev kVal (t : Silmaril.Wasm.IntType) : Elab.IValType := ⟨Convert.numType (.int t), none⟩

/-- The argument shapes of a `KTree` call. -/
def KCallArg (d : InstrDesc Loc) : Prop :=
  (∃ x, d = .get x) ∨ (∃ op a b, d = .binOp op a b) ∨ (∃ f args, d = .call f args) ∨
    (∃ s, d = .int s) ∨ (∃ op a, d = .unOp op a) ∨ (∃ v typ, d = .cast v typ)

end Silmaril.Wasm.Wax.Full.Decompile.Param
