module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CanonDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CanonDecl

public section

/-! # Iso-recursive type equality: the canonical classes decide it

* `eqv_iff_typeEq`: for a type section whose references stay in scope (`RefsInScope`),
  `(TypeEnv.ofGroups gs).eqv x y = true ↔ TypeEq gs x y`, for every `x` and `y`. Out of range
  both sides are false: `TypeEq` places `x` and `y` in groups of `gs`.
* `refsInScope_of_checkTypes`: a type section that `checkTypes` accepts has its references in
  scope (the `refsInScope` field of `TypeSection.TypeDefOk`).
* `eqv_iff_typeEq_of_checkTypes`: the two together, with no other premise.

`TypeEq` does not mention `canonTable`, `eqv` or canonical keys. The proof uses `canonTable`'s
invariant through `Canon.Thms`. Completeness also needs stored keys to be distinct; that is
not part of `Canon.Thms` (which only associates each group with some stored key), and is
proved separately from `canonStep` itself. No fuel. Proofs in
`Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CanonDecl`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Type equivalence is iso-recursive equality**, for references in scope. -/
theorem eqv_iff_typeEq {gs : List BRecType} (hs : RefsInScope gs) (x y : Nat) :
    (TypeEnv.ofGroups gs).eqv x y = true ↔ TypeEq gs x y :=
  Proofs.Wasm.Wax.Full.Compile.Validate.CanonDecl.eqv_iff_typeEq gs hs x y

/-- A type section that `checkTypes` accepts has its references in scope. -/
theorem refsInScope_of_checkTypes {gs : List BRecType} (h : checkTypes gs = .ok ()) :
    RefsInScope gs :=
  Proofs.Wasm.Wax.Full.Compile.Validate.CanonDecl.refsInScope_of_checkTypes h

/-- **Type equivalence in an accepted type section is iso-recursive equality.** -/
theorem eqv_iff_typeEq_of_checkTypes {gs : List BRecType} (h : checkTypes gs = .ok ())
    (x y : Nat) : (TypeEnv.ofGroups gs).eqv x y = true ↔ TypeEq gs x y :=
  eqv_iff_typeEq (refsInScope_of_checkTypes h) x y

end Silmaril.Wasm.Wax.Full.Validate
