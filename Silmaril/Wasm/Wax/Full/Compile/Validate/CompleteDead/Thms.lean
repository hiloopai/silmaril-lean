module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteNest.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteDead

public section

/-! # Completeness for the judgement with bottom types on `fragDL`, with dead code

`fragDL` (`CompleteDead.Defs`) is a **syntactic** fragment: `fragF2` plus the terminators
`unreachable`, `br`, `return`, `throw` and `throw_ref` at any position and nesting depth,
including dead code after them. In dead code the checker's operand stack is polymorphic and
may hold bottom operands; the bottom-typed judgement (`BodyB`, `DeclBot`) may type it with
`bot`, the bottom reference type, or any value types (for example
`unreachable; select; ref.is_null`). On `fragDL`:

* `checkBody_completeD`: a `BodyB`-typed body is accepted, in any context whose subtyping
  satisfies the laws (`Ctx.SubLaws`) and has only reference types above reference types
  (`Ctx.RefUp`). Both hold for module contexts (`moduleCtx_refUp`).
* `checkModule_ok_iff_bodyD`: when every body is in `fragDL`, `checkModule m cd = .ok` is
  equivalent to the proposal gate, `checkTypes` and `checkDecls` passing (these stay
  executable), and every body being `CodeTypedB`. Soundness is `Link`'s `checkBody_sound`
  (`fragDL ⊆ fragF3`); completeness is the new direction.

The proof relates the checker's state to the declarative operand types (the checker's
operands are pointwise at least as precise, with extra operand types only below a polymorphic
stack) and is one mutual structural induction on the syntax. There is no fuel and no size or
depth bound.

**Not covered:** `br_table`, `return_call*`, `br_on_*`, `ref.get_desc`,
`ref.cast_desc_eq`, the extern/any conversions and legacy `try` (all in `fragF3`).
Completeness against `BodyB` there is still open.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Module contexts have only reference types above reference types. -/
theorem moduleCtx_refUp (m : Module) (cd : Bool) : (moduleCtx m cd).RefUp :=
  Proofs.Wasm.Wax.Full.Compile.Validate.moduleCtx_refUp m cd

/-- **Body completeness for `BodyB`** on `fragDL`, dead code included. -/
theorem checkBody_completeD {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {n : Nat}
    {body : List BInstr} (hf : fragDL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeD L R hf h

/-- `fragDL` contains `fragNT`. -/
theorem fragDL_of_fragNT {l : List BInstr} (h : fragNT l = true) : fragDL l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragDL_of_fragNT l h

/-- `fragDL` code is in the soundness fragment `fragF3`. -/
theorem fragF3L_of_fragDL {l : List BInstr} (h : fragDL l = true) : fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_fragDL l h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragDL`. -/
theorem checkModule_ok_iff_bodyD {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragDL c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyD hf

end Silmaril.Wasm.Wax.Full.Validate
