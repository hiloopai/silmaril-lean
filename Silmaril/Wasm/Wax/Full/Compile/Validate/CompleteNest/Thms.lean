module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteNest.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteNest

public section

/-! # Completeness for the judgement with bottom types on `fragNT`

`fragNT` (`CompleteNest.Defs`) is a **syntactic** fragment. It widens `fragF2T` by allowing a
terminator (`unreachable`, `br`, `return`, `throw`, `throw_ref`) at the end of every
`block`, `loop`, `if` arm and `try_table` body, at any depth, as well as at the end of the
function body. On `fragNT`:

* `checkBody_completeN`: a `BodyB`-typed body is accepted, in any context whose subtyping
  satisfies the laws (`Ctx.SubLaws`).
* `checkModule_ok_iff_bodyN`: when every body is in `fragNT`, `checkModule m cd = .ok` is
  equivalent to the proposal gate, `checkTypes` and `checkDecls` passing (these stay
  executable), and every body being `CodeTypedB`. Soundness is `Link`'s `checkBody_sound`
  (`fragNT ⊆ fragF3`); completeness is the new direction.

The proof is one mutual structural induction on the syntax: a structured instruction whose
body ends in a terminator still yields its declared results on a reachable stack. There is
no fuel and no size or depth bound.

**Not covered:** code after a terminator (dead code, where bottom operands flow into later
instructions), and `br_table`, `return_call*`, `br_on_*`, legacy `try`. Completeness
against `BodyB` there is still open.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Body completeness for `BodyB`** on `fragNT`. -/
theorem checkBody_completeN {C : Ctx} (L : C.SubLaws) {n : Nat} {body : List BInstr}
    (hf : fragNT body = true) (h : BodyB C n body) : checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeN L hf h

/-- `fragNT` contains `fragF2T`. -/
theorem fragNT_of_fragF2T {l : List BInstr} (h : fragF2T l = true) : fragNT l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragNT_of_fragF2T h

/-- `fragNT` code is in the soundness fragment `fragF3`. -/
theorem fragF3L_of_fragNT {l : List BInstr} (h : fragNT l = true) : fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_fragNT l h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragNT`. -/
theorem checkModule_ok_iff_bodyN {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragNT c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyN hf

end Silmaril.Wasm.Wax.Full.Validate
