module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteConv

public section

/-! # Completeness for the judgement with bottom types on `fragVL`

`fragVL` (`CompleteConv.Defs`) is a **syntactic** fragment: `fragBL` (`CompleteBrNull`)
plus `extern.convert_any` and `any.convert_extern`, at any position and nesting depth, dead
code included. The conversions keep their operand's nullability, so completeness also uses
`Ctx.NullLaws`, which holds for module contexts (`moduleCtx_nullLaws`). On `fragVL`:

* `checkBody_completeVL`: a `BodyB`-typed body is accepted under `Ctx.SubLaws`,
  `Ctx.RefUp` and `Ctx.NullLaws`, for the conversions' `InstrT` rules and their bottom rules.
* `checkModule_ok_iff_bodyVL`: when every body is in `fragVL`, `checkModule m cd = .ok` is
  equivalent to the proposal gate, `checkTypes` and `checkDecls` passing, and every body
  being `CodeTypedB`. `checkTypes` and `checkDecls` stay executable checks; this is about
  body acceptance only. Soundness is `Link`'s `checkBody_sound` (`fragVL ⊆ fragF3`).

There is no fuel and no size or depth bound.

**Not covered:** `br_on_cast*`, `ref.get_desc`, `ref.cast_desc_eq`, `br_on_cast_desc_eq*`
and legacy `try` (all in `fragF3`).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Module contexts satisfy the nullability laws. -/
theorem moduleCtx_nullLaws (m : Module) (cd : Bool) : (moduleCtx m cd).NullLaws :=
  Proofs.Wasm.Wax.Full.Compile.Validate.moduleCtx_nullLaws m cd

/-- **Body completeness for `BodyB`** on `fragVL`. -/
theorem checkBody_completeVL {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    {n : Nat} {body : List BInstr} (hf : fragVL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeVL L R N hf h

/-- `fragVL` contains `fragBL`. -/
theorem fragVL_of_fragBL {l : List BInstr} (h : fragBL l = true) : fragVL l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragVL_of_fragBL h

/-- `fragVL` code is in the soundness fragment `fragF3`. -/
theorem fragF3L_of_fragVL {l : List BInstr} (h : fragVL l = true) : fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_fragVL h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragVL`. -/
theorem checkModule_ok_iff_bodyVL {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragVL c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyVL hf

end Silmaril.Wasm.Wax.Full.Validate
