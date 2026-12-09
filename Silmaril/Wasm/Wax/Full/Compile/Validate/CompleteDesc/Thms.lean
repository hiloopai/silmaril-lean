module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteCast.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteDesc

public section

/-! # Completeness for the judgement with bottom types on `fragGL`

`fragGL` (`CompleteDesc.Defs`) is a **syntactic** fragment: `fragKL` (`CompleteCast`) plus
`ref.get_desc`, at any position and nesting depth, dead code included. The checker infers
the descriptor's exactness from the operand, so it may push `(ref (exact d))` where a
derivation chose `(ref d)`; `Ctx.DescLaws` makes that result match. On `fragGL`:

* `checkBody_completeGL`: a `BodyB`-typed body is accepted under `Ctx.SubLaws`,
  `Ctx.RefUp`, `Ctx.NullLaws` and `Ctx.DescLaws`.
* `moduleCtx_descLaws`: module contexts satisfy `Ctx.DescLaws` when `checkTypes` passes.
* `checkModule_ok_iff_bodyGL`: when every body is in `fragGL`, `checkModule m cd = .ok` is
  equivalent to the proposal gate, `checkTypes` and `checkDecls` passing, and every body
  being `CodeTypedB`. The context laws are discharged from these conditions; the fragment
  hypothesis and the conditions on the right stay. `checkTypes` and `checkDecls` stay
  executable checks; this is about body acceptance only. Soundness is `Link`'s
  `checkBody_sound` (`fragGL ⊆ fragF3`).

There is no fuel and no size or depth bound.

**Not covered:** legacy `try` (in `fragF3`).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Body completeness for `BodyB`** on `fragGL`. -/
theorem checkBody_completeGL {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    (D : C.DescLaws) {n : Nat} {body : List BInstr} (hf : fragGL body = true)
    (h : BodyB C n body) : checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeGL L R N D hf h

/-- Module contexts satisfy the descriptor laws once the type section is accepted. -/
theorem moduleCtx_descLaws {m : Module} {cd : Bool} (ht : checkTypes m.types = .ok ()) :
    (moduleCtx m cd).DescLaws :=
  Proofs.Wasm.Wax.Full.Compile.Validate.moduleCtx_descLaws ht

/-- `fragGL` contains `fragKL`. -/
theorem fragGL_of_fragKL {l : List BInstr} (h : fragKL l = true) : fragGL l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragGL_of_fragKL h

/-- `fragGL` code is in the soundness fragment `fragF3`. -/
theorem fragF3L_of_fragGL {l : List BInstr} (h : fragGL l = true) : fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_fragGL h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragGL`. -/
theorem checkModule_ok_iff_bodyGL {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragGL c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyGL hf

end Silmaril.Wasm.Wax.Full.Validate
