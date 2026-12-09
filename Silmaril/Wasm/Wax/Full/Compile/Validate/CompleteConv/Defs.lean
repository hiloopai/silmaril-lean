module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteBrNull.Defs

@[expose] public section

/-! # `extern.convert_any` and `any.convert_extern`, dead code included

`fragVL` is `fragBL` (`CompleteBrNull`) plus the two conversions, at any position and
nesting depth. The conversions keep the operand's nullability, so completeness uses two
facts about nullability in the subtyping relation (`Ctx.NullLaws`), which hold for module
contexts. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Nullability in subtyping: a nullable reference type is only below nullable ones, and
the non-null `extern` and `any` references are below their nullable versions. -/
structure Ctx.NullLaws (C : Ctx) : Prop where
  mono : ∀ r s : RefType Nat, C.sub (.ref r) (.ref s) = true → r.nullable = true →
    s.nullable = true
  widenExtern : C.sub (.ref ⟨false, .extern⟩) (.ref ⟨true, .extern⟩) = true
  widenAny : C.sub (.ref ⟨false, .any⟩) (.ref ⟨true, .any⟩) = true

/-- `brNullFlat` and the extern/any conversions. -/
def convFlat (i : BInstr) : Bool :=
  brNullFlat i || match i with
    | .externConvertAny | .anyConvertExtern => true
    | _ => false

/-- `fragBL` with the extern/any conversions. -/
abbrev fragVL : List BInstr → Bool := fragCL convFlat

end Silmaril.Wasm.Wax.Full.Validate
