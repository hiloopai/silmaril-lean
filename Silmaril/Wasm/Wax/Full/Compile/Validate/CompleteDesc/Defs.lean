module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteCast.Defs

@[expose] public section

/-! # `ref.get_desc`, dead code included

`fragGL` is `fragKL` (`CompleteCast`) plus `ref.get_desc`, at any position and nesting
depth. The checker infers the exactness of the descriptor from the operand: it may push
`(ref (exact d))` where a derivation chose `(ref d)`. Completeness therefore uses two facts
about exact types (`Ctx.DescLaws`): an exact type is below the inexact one, and descriptor
indices are type indices. Module contexts satisfy them once `checkTypes` passes. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Exact types and descriptor indices. -/
structure Ctx.DescLaws (C : Ctx) : Prop where
  exactSub : ∀ (x : Nat) (n : Bool), x < C.types.size →
    C.sub (.ref ⟨n, .exact x⟩) (.ref ⟨n, .type x⟩) = true
  descRange : ∀ (x d : Nat) (s : BSubType), C.types[x]? = some s → s.descriptor = some d →
    d < C.types.size

/-- `castFlat` and `ref.get_desc`. -/
def descFlat (i : BInstr) : Bool :=
  castFlat i || match i with
    | .refGetDesc _ => true
    | _ => false

/-- `fragKL` with `ref.get_desc`. -/
abbrev fragGL : List BInstr → Bool := fragCL descFlat

end Silmaril.Wasm.Wax.Full.Validate
