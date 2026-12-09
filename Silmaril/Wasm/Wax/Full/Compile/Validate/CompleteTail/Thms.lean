module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteTail

public section

/-! # Completeness for the judgement with bottom types on `fragF2T`

`fragF2T` (`CompleteTail.Defs`) is the **syntactic** fragment `fragF2` widened by one
terminator at the end of a sequence: `unreachable`, `br`, `return`, `throw` or `throw_ref`.
After the terminator the operand stack is polymorphic, and the body's final operand types
may be bottom operands (`BodyB`, `DeclBot`). On `fragF2T`:

* `seqB_val`/`seqOkB_val` (proofs): on `fragF2`, from a reachable stack, the bottom-typed
  judgement is `SeqT` (no rule can introduce a bottom operand there).
* `checkBody_completeB`: a `BodyB`-typed body is accepted, in any context whose subtyping
  satisfies the laws (`Ctx.SubLaws`).
* `checkModule_ok_iff_bodyB`: when every body is in `fragF2T`, `checkModule m cd = .ok` is
  equivalent to the proposal gate, `checkTypes` and `checkDecls` passing (these stay
  executable), and every body being `CodeTypedB` (declared type, valid locals, `BodyB`).
  Soundness is `Link`'s `checkBody_sound` (`fragF2T ⊆ fragF3`); completeness is new.

The proofs are structural (principal completeness of `fragF2`, then the terminator step and
`finish` on a polymorphic stack). There is no fuel and no size or depth bound.

**Not covered:** code after a terminator (dead code, where bottom operands flow into later
instructions), terminators nested inside structured instructions, and `br_table`,
`return_call*`, `br_on_*`, legacy `try`. Completeness against `BodyB` there is still open.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Body completeness for `BodyB`** on `fragF2T`. -/
theorem checkBody_completeB {C : Ctx} (L : C.SubLaws) {n : Nat} {body : List BInstr}
    (hf : fragF2T body = true) (h : BodyB C n body) : checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeB L hf h

/-- `fragF2T` code is in the soundness fragment `fragF3`. -/
theorem fragF3L_of_fragF2T {l : List BInstr} (h : fragF2T l = true) : fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_fragF2T h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragF2T`. -/
theorem checkModule_ok_iff_bodyB {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragF2T c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyB hf

end Silmaril.Wasm.Wax.Full.Validate
