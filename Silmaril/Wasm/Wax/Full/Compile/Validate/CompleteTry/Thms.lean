module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompleteTry

public section

/-! # Completeness for the judgement with bottom types, on the whole fragment `fragF3`

`fragC` (`CompletePoly`) now descends into legacy `try`: its body, each `catch` handler
(from the tag's parameters) and the `catch_all` (from an empty stack). So every fragment
built with it covers legacy `try`, and `fragGL` (`CompleteDesc`) equals the soundness
fragment `fragF3` (`fragGL_iff_fragF3L`). `fragF3` contains every body without `hinted`
wrappers (`Link`'s `fragF3L_of_noHint`), so every payload body. Consequences:

* `checkBody_ok_iff_bodyB`: on `fragF3`, in a context satisfying `Ctx.SubLaws`,
  `Ctx.RefUp`, `Ctx.NullLaws` and `Ctx.DescLaws`, the checker accepts a body exactly when
  it is `BodyB`-typed.
* `checkModule_ok_iff_bodyB_noHint`: for every module whose bodies are hint-free,
  `checkModule m cd = .ok` is equivalent to the proposal gate, `checkTypes` and
  `checkDecls` passing, and every body being `CodeTypedB`.

This is **full instruction-body coverage**: it covers every instruction of a hint-free
body. It is not completeness of the type and declaration checks: `checkTypes` and
`checkDecls` remain executable conditions in the statement, with no declarative
characterization here. Bodies with `hinted` wrappers are outside `fragF3`.

There is no fuel and no size or depth bound. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **`fragGL` is the soundness fragment.** -/
theorem fragGL_iff_fragF3L (l : List BInstr) : fragGL l = true ↔ fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragGL_iff_fragF3L l

/-- **Body completeness on `fragF3`.** -/
theorem checkBody_completeF3 {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    (D : C.DescLaws) {n : Nat} {body : List BInstr} (hf : fragF3L body = true)
    (h : BodyB C n body) : checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeF3 L R N D hf h

/-- **The body verdict is `BodyB`** on `fragF3`, in lawful contexts. -/
theorem checkBody_ok_iff_bodyB {C : Ctx} (L : C.SubLaws) (R : C.RefUp) (N : C.NullLaws)
    (D : C.DescLaws) {n : Nat} {body : List BInstr} (hf : fragF3L body = true) :
    checkBody C n body = .ok () ↔ BodyB C n body :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_ok_iff_bodyB L R N D hf

/-- **The module verdict, characterized by `BodyB`**, for every module whose bodies are
hint-free. `checkTypes` and `checkDecls` stay executable conditions. -/
theorem checkModule_ok_iff_bodyB_noHint {m : Module} {cd : Bool}
    (hh : ∀ c ∈ m.code, ∀ j ∈ preorderList c.body, isHintedNode j = false) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyB_noHint hh

end Silmaril.Wasm.Wax.Full.Validate
