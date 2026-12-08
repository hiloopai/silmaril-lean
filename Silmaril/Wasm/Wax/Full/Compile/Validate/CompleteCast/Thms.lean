module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteCast.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteCast

public section

/-! # Completeness for the judgement with bottom types on `fragKL`

`fragKL` (`CompleteCast.Defs`) is a **syntactic** fragment: `fragVL` (`CompleteConv`) plus
`br_on_cast`, `br_on_cast_fail`, `br_on_cast_desc_eq`, `br_on_cast_desc_eq_fail` and
`ref.cast_desc_eq`, at any position and nesting depth, dead code included. Their annotations
fix the operand and result types: the checker pops the annotated types, which the operands
match, and pushes exactly the declared results. On `fragKL`:

* `checkBody_completeKL`: a `BodyB`-typed body is accepted under `Ctx.SubLaws`,
  `Ctx.RefUp` and `Ctx.NullLaws` (the latter for the conversions of `fragVL`).
* `checkModule_ok_iff_bodyKL`: when every body is in `fragKL`, `checkModule m cd = .ok` is
  equivalent to the proposal gate, `checkTypes` and `checkDecls` passing, and every body
  being `CodeTypedB`; module contexts discharge the three laws. `checkTypes` and
  `checkDecls` stay executable checks; this is about body acceptance only. Soundness is
  `Link`'s `checkBody_sound` (`fragKL ⊆ fragF3`).

There is no fuel and no size or depth bound.

**Not covered:** `ref.get_desc` (its result's exactness is inferred from the operand) and
legacy `try` (both in `fragF3`).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Body completeness for `BodyB`** on `fragKL`. -/
theorem checkBody_completeKL {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    {n : Nat} {body : List BInstr} (hf : fragKL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeKL L R N hf h

/-- `fragKL` contains `fragVL`. -/
theorem fragKL_of_fragVL {l : List BInstr} (h : fragVL l = true) : fragKL l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragKL_of_fragVL h

/-- `fragKL` code is in the soundness fragment `fragF3`. -/
theorem fragF3L_of_fragKL {l : List BInstr} (h : fragKL l = true) : fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_fragKL h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragKL`. -/
theorem checkModule_ok_iff_bodyKL {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragKL c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyKL hf

end Silmaril.Wasm.Wax.Full.Validate
