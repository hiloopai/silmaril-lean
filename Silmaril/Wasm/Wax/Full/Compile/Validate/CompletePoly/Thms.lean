module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompletePoly.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CompletePoly

public section

/-! # Completeness for the judgement with bottom types on `fragPL`

`fragPL` (`CompletePoly.Defs`) is a **syntactic** fragment. It is `fragDL`
(`CompleteDead`) plus `br_table`, `return_call`, `return_call_ref` and
`return_call_indirect`, at any position and nesting depth, dead code included. On `fragPL`:

* `checkBody_completeP`: a `BodyB`-typed body is accepted under `Ctx.SubLaws` and
  `Ctx.RefUp`, as in `CompleteDead`.
* `checkModule_ok_iff_bodyP`: when every body is in `fragPL`, `checkModule m cd = .ok` is
  equivalent to the proposal gate, `checkTypes` and `checkDecls` passing (these stay
  executable checks, and nothing here is about their completeness), and every body being
  `CodeTypedB`. Soundness is `Link`'s `checkBody_sound` (`fragPL ⊆ fragF3`).

The proof abstracts `CompleteDead`'s induction over the flat steps: the closure `fragC p` of
any predicate `p` whose steps preserve the state relation is complete. `br_table` is
accepted when its operands match every label, after a subtyping step for the `InstrT` rule;
the tail calls are accepted when their operands match the callee's parameters. There is no
fuel and no size or depth bound.

**Not covered:** `br_on_*`, `ref.get_desc`, `ref.cast_desc_eq`, the extern/any conversions
and legacy `try` (all in `fragF3`).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- **Body completeness for `BodyB`** on `fragPL`, dead code included. -/
theorem checkBody_completeP {C : Ctx} (L : C.SubLaws) (R : C.RefUp) {n : Nat}
    {body : List BInstr} (hf : fragPL body = true) (h : BodyB C n body) :
    checkBody C n body = .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_completeP L R hf h

/-- `fragPL` contains `fragDL`. -/
theorem fragPL_of_fragDL {l : List BInstr} (h : fragDL l = true) : fragPL l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragPL_of_fragDL l h

/-- `fragPL` code is in the soundness fragment `fragF3`. -/
theorem fragF3L_of_fragPL {l : List BInstr} (h : fragPL l = true) : fragF3L l = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_fragPL l h

/-- **The module verdict, characterized by `BodyB`** when every body is in `fragPL`. -/
theorem checkModule_ok_iff_bodyP {m : Module} {cd : Bool}
    (hf : ∀ c ∈ m.code, fragPL c.body = true) :
    checkModule m cd = .ok ↔
      (cd = true ∨ Proposal.customDescriptors ∉ m.proposals) ∧
      checkTypes m.types = .ok () ∧ checkDecls m (moduleCtx m cd) = .ok () ∧
      ∀ p ∈ m.code.zipIdx, CodeTypedB m cd p :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_ok_iff_bodyP hf

end Silmaril.Wasm.Wax.Full.Validate
