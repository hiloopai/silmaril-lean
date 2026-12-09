module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Complete.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Complete

public section

/-! # The module verdict and declarative typing on reachable structured code

`Link` gives soundness of `checkModule` into the judgement with bottom types (`BodyB`) for
every hint-free body. This file adds the converse on the fragment `fragF2` (`Decl`): code
without unreachable code or stack-polymorphic instructions. That fragment has fixed-type
instructions (numeric, memory, table, GC, `call`, `call_ref`, …), `nop`, `drop`, `select`,
`local.*`, `br_if`, `ref.is_null`, `ref.as_non_null`, closed under `block`, `loop`, `if` and
`try_table`, for any number of functions. On it, the verdict is characterized by the
standard declarative judgement `BodyT`, which has no bottom type:

* `checkBody_complete`: a `BodyT`-typed body is accepted, in any context whose subtyping
  satisfies the laws (`Ctx.SubLaws`).
* `checkBody_bodyT`: an accepted body is `BodyT`-typed (no hypothesis on the context).
* `checkModule_of_bodyT`: a module is accepted when the proposal gate passes, its types and
  declarations pass, and every body is `CodeTyped`. The laws hold because the type section
  passes (`moduleCtx_subLaws`, with `TypeEnv.Wf` from `checkTypes`).
* `checkModule_ok_iff_bodyT`: when every body is in `fragF2`, that condition is exactly
  `checkModule m cd = .ok`.

The proofs are structural, by principal completeness (`checkSeq_principal`) and soundness
(`checkSeq_sound_structured`) of the sequence checker. There is no fuel and no size bound:
`checkSeq` and `checkBody` are structurally recursive, so these hold for bodies of any size
and nesting depth.

**Not covered:** bodies outside `fragF2` (unreachable code, `br`, `br_table`, `return`,
`unreachable`, `throw`, `br_on_*`, legacy `try`). There, completeness against `BodyB` is still
open; `Link` has soundness for them.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Body completeness** on `fragF2`. -/
theorem checkBody_complete {C : Ctx} (L : C.SubLaws) {n : Nat} {body : List BInstr}
    (hf : fragF2L body = true) (h : BodyT C n body) : checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_complete L hf h

/-- **Body soundness into `BodyT`** on `fragF2`. -/
theorem checkBody_bodyT {C : Ctx} {n : Nat} {body : List BInstr} (hf : fragF2L body = true)
    (h : checkBody C n body = .ok ()) : BodyT C n body :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_bodyT hf h

/-- **Module completeness** on `fragF2`. -/
theorem checkModule_of_bodyT {m : Module} {cd : Bool}
    (hp : cd = true ∨ Proposal.customDescriptors ∉ m.proposals)
    (ht : checkTypes m.types = .ok ()) (hd : checkDecls m (moduleCtx m cd) = .ok ())
    (hf : ∀ c ∈ m.code, fragF2L c.body = true)
    (hb : ∀ p ∈ m.code.zipIdx, CodeTyped m cd p) :
    checkModule m cd = .ok :=
  (Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyT hf).mpr ⟨hp, ht, hd, hb⟩

/-- **The module verdict, characterized** when every body is in `fragF2`. -/
theorem checkModule_ok_iff_bodyT {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragF2L c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTyped m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyT hf

end Silmaril.Wasm.Wax.Full.Validate
