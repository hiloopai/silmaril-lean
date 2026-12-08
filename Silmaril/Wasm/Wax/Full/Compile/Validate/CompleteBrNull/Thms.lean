module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteBrNull.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteBrNull

public section

/-! # Completeness for the judgement with bottom types on `fragBL`

`fragBL` (`CompleteBrNull.Defs`) is a **syntactic** fragment: `fragPL` (`CompletePoly`)
plus `br_on_null` and `br_on_non_null`, at any position and nesting depth, dead code
included. On `fragBL`:

* `checkBody_completeBL`: a `BodyB`-typed body is accepted under `Ctx.SubLaws` and
  `Ctx.RefUp`. Both null branches are covered for their `InstrT` rules (a reference
  operand; for `br_on_non_null`, its non-null version matches the label's last type) and
  for their bottom rules (`brOnNullBot`, `brOnNonNullBot`).
* `checkModule_ok_iff_bodyBL`: when every body is in `fragBL`, `checkModule m cd = .ok` is
  equivalent to the proposal gate, `checkTypes` and `checkDecls` passing, and every body
  being `CodeTypedB`. `checkTypes` and `checkDecls` stay executable checks; this is about
  body acceptance only. Soundness is `Link`'s `checkBody_sound` (`fragBL ⊆ fragF3`).

There is no fuel and no size or depth bound.

**Not covered:** `br_on_cast*`, `ref.get_desc`, `ref.cast_desc_eq`, `br_on_cast_desc_eq*`,
the extern/any conversions and legacy `try` (all in `fragF3`).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Body completeness for `BodyB`** on `fragBL`. -/
theorem checkBody_completeBL {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {n : Nat}
    {body : List BInstr} (hf : fragBL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeBL L R hf h

/-- `fragBL` contains `fragPL`. -/
theorem fragBL_of_fragPL {l : List BInstr} (h : fragPL l = true) : fragBL l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragBL_of_fragPL h

/-- `fragBL` code is in the soundness fragment `fragF3`. -/
theorem fragF3L_of_fragBL {l : List BInstr} (h : fragBL l = true) : fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_fragBL h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragBL`. -/
theorem checkModule_ok_iff_bodyBL {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragBL c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyBL hf

end Silmaril.Wasm.Wax.Full.Validate
