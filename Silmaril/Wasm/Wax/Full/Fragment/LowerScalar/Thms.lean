module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Defs
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalar

@[expose] public section

/-! # Lowering commutation on the scalar subprofile: theorems

**Instruction selection** (every operator, cast and scalar type):
* `binop_commutes`, `plainCast_commutes`, `signedCast_commutes` and `valType_commutes`: the
  fragment's table and the full table, followed by resolution and the bridge, select the
  same Core instruction, and reject the same pairs. Neither table is assumed: both are
  compared case by case.

**Expressions** (`scalarCode`: scalar locals, binary operators, `!`, `-`):
* `fragment_value_scalar`: the fragment dispatcher `Elab.value` produces the specified code
  and type, for any expected type and any state, which it leaves unchanged.
* `full_lowerAt_scalar`: the full dispatcher `Lower.lowerAt` produces, from any typed tree
  that is typing-agreeing (`TypedAs`), code whose resolution is the specified code.
* `scalar_lowering_commutes`: hence both lowerings give the same Core code.

These are universal on the subprofile. They take as hypotheses only:
* the input-side local environment (`VarsAgree`, `LocalsAgree`);
* the typing agreement of the full typed tree (`TypedAs`);
* a nesting depth below the fuel.

They do not assume equal outputs or a checker's acceptance. That the full elaborator
produces a `TypedAs` tree, and that function-level locals agree, are the next obligations
(`docs/projects/wasm/wasm-wax-fragment-inclusion.md`).
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

theorem binop_commutes (renv : Resolve.Env) (ls : Resolve.Labels) (o : Wax.Binop) (k : Scalar)
    (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    runFrag (Wax.Elab.binopCode o k.core) env st =
      (fullBinopCore renv ls (embedBinop o) k).map (fun w => ([w], st)) :=
  Proofs.binop_commutes renv ls o k env st

theorem plainCast_commutes (renv : Resolve.Env) (ls : Resolve.Labels) (a b : Scalar)
    (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    runFrag (Wax.Elab.plainCastCode a.core b.core) env st =
      (fullCastCore renv ls (.valtype b.full) a b).map (·, st) :=
  Proofs.plainCast_commutes renv ls a b env st

theorem signedCast_commutes (renv : Resolve.Env) (ls : Resolve.Labels) (a : Scalar)
    (k : Wax.NumKind) (s : Wax.Signage) (strict : Bool) (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    runFrag (Wax.Elab.signedCastCode a.core k s strict) env st =
      (fullCastCore renv ls (.signedtype (embedNumKind k) (embedSignage s) strict) a
        (Scalar.ofNumKind k)).map (·, st) :=
  Proofs.signedCast_commutes renv ls a k s strict env st

theorem valType_commutes (remap : String → String) (renv : Resolve.Env) (k : Scalar)
    (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    runFrag (Wax.Elab.valType k.wax) env st = (fullValTypeCore remap renv k).map (·, st) :=
  Proofs.valType_commutes remap renv k env st

/-- The fragment dispatcher computes the specified code of a scalar expression. -/
theorem fragment_value_scalar {Γ : ScalarLocals} {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env)
    (hv : VarsAgree Γ ctx) {e : Wax.Instr} {c : List Silmaril.Wasm.Instr} {k : Scalar}
    (he : scalarCode Γ e = some (c, k)) {fuel : Nat} (hf : scalarDepth e < fuel)
    (exp : Option Silmaril.Wasm.ValType) (st : Wax.Elab.St) :
    ((Wax.Elab.value fuel ctx e exp).run env).run st = .ok ((c, k.core), st) :=
  Proofs.frag_value Γ ctx env hv fuel e c k he hf exp st

/-- The full dispatcher lowers a typing-agreeing tree of a scalar expression to code whose
resolution is the specified code. -/
theorem full_lowerAt_scalar (lanes : List Lower.LowerLane) (T : Typing) {Γ : ScalarLocals}
    (renv : Resolve.Env) (ls : Resolve.Labels) {s : Lower.LState} (hl : LocalsAgree Γ s renv)
    {e : Wax.Instr} {c : List Silmaril.Wasm.Instr} {k : Scalar} {τ : TypedInstr}
    (he : scalarCode Γ e = some (c, k)) (ht : TypedAs T Γ e τ) {n : Nat} (hn : scalarDepth e < n) :
    ∃ code, ((Lower.lowerAt lanes n τ).run T).run s = .ok (code, s) ∧
      codeCore renv ls code = some c :=
  Proofs.full_lower lanes T Γ renv ls s hl n e c k τ he ht hn

/-- **Lowering commutation on the scalar subprofile.** For a scalar expression `e`:
* the fragment elaborates it to code `c`;
* the full lowering of any typing-agreeing tree, with the production fuel, produces code that
  resolves to the same `c`.

Any registered lanes, any typing and any states are allowed, subject to the stated
agreements. -/
theorem scalar_lowering_commutes (lanes : List Lower.LowerLane) (T : Typing) {Γ : ScalarLocals}
    {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env) (hv : VarsAgree Γ ctx) (renv : Resolve.Env)
    (ls : Resolve.Labels) {s : Lower.LState} (hl : LocalsAgree Γ s renv) {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k : Scalar} {τ : TypedInstr}
    (he : scalarCode Γ e = some (c, k)) (ht : TypedAs T Γ e τ)
    (hd : scalarDepth e < Lower.dispatchFuel) {fuel : Nat} (hf : scalarDepth e < fuel)
    (exp : Option Silmaril.Wasm.ValType) (st : Wax.Elab.St) :
    ((Wax.Elab.value fuel ctx e exp).run env).run st = .ok ((c, k.core), st) ∧
      ∃ code, ((Lower.lowerWith lanes τ).run T).run s = .ok (code, s) ∧
        codeCore renv ls code = some c :=
  ⟨fragment_value_scalar env hv he hf exp st, full_lowerAt_scalar lanes T renv ls hl he ht hd⟩

end Silmaril.Wasm.Wax.Full.Fragment
