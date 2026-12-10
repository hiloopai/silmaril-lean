module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Typing.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarTyping

@[expose] public section

/-! # Typing agreement for the scalar subprofile: theorems

* **Union-find facts:** `store_make_get_old`, `store_make_get_new`, `store_merge_get`. They
  hold for any store, with no well-formedness hypothesis, because `find` provably reaches a root
  within the store's size.
* `elabAt_scalar_settled`: the production elaborator `Elab.elabAt` builds the embedding of a
  scalar expression into a `Settled` typed tree, changing only the store, which it frames.
* `settled_typedAs`: such a tree satisfies `TypedAs` at the resulting store.
* `scalar_elab_lowering_commutes`: elaboration and lowering, composed. For a scalar expression
  `e`, the fragment's `Elab.value` produces code `c`. The full `elabWith` on `embedInstr l e`,
  followed by `lowerWith` under the resulting typing, produces code that resolves to the same
  `c`. `TypedAs` is no longer a hypothesis.

What remains assumed is input-side: the local environments (`EnvOk`, `VarsAgree`,
`LocalsAgree`) and depth below the fuel. Function-level setup that establishes them, literals,
and module assembly are the next obligations (`docs/projects/wasm/wasm-wax-fragment-inclusion.md`).
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- A fresh cell leaves every settled cell's value unchanged. -/
theorem store_make_get_old {s : Store} {x : Cell} {w v : InferredType} (hx : s.get x = w)
    (hw : w ≠ .error) : (s.make v).2.get x = w :=
  Proofs.UF.make_get_old hx hw

theorem store_make_get_new (s : Store) (v : InferredType) : (s.make v).2.get (s.make v).1 = v :=
  Proofs.UF.make_get_new s v

/-- **Merge on settled cells**: a cell in either merged class reads the new value, and every
other settled cell keeps its value. -/
theorem store_merge_get {s : Store} {a b x : Cell} {va vb w v : InferredType} (ha : s.get a = va)
    (hva : va ≠ .error) (hb : s.get b = vb) (hvb : vb ≠ .error) (hx : s.get x = w)
    (hw : w ≠ .error) :
    (s.merge a b v).get x = if s.find x = s.find a ∨ s.find x = s.find b then v else w :=
  Proofs.UF.merge_get ha hva hb hvb hx hw

/-- **The synthesis invariant of the full elaborator** on scalar expressions. -/
theorem elabAt_scalar_settled (cfg : Config) (menv : ModuleEnv) {Γ : ScalarLocals} (l : Loc)
    {e : Wax.Instr} {c : List Silmaril.Wasm.Instr} {k : Scalar} (he : scalarCode Γ e = some (c, k))
    {n : Nat} (hn : scalarDepth e < n) {σ : State} (henv : EnvOk Γ σ) :
    ∃ τ S', elabAt cfg n (embedInstr l e) menv σ = .ok (τ, { σ with store := S' }) ∧
      Settled S' Γ e τ ∧ Frame σ.store S' :=
  Proofs.elab_scalar cfg menv Γ l n e c k he hn σ henv

/-- The synthesis invariant implies typing agreement. -/
theorem settled_typedAs {S : Store} (info : TypeInfo) {Γ : ScalarLocals} {e : Wax.Instr}
    {τ : TypedInstr} (h : Settled S Γ e τ) : TypedAs ⟨S, info⟩ Γ e τ :=
  Proofs.settled_typedAs e τ h

/-- **Elaboration and lowering commute on the scalar subprofile.**
* The fragment elaborates `e` to code `c`.
* The production full elaborator elaborates `embedInstr l e` to a typed tree `τ`.
* For any type information, the full lowering of `τ` under the resulting store produces code
  that resolves to the same `c`. -/
theorem scalar_elab_lowering_commutes (cfg : Config) (menv : ModuleEnv)
    (lanes : List Lower.LowerLane) {Γ : ScalarLocals} (l : Loc) {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k : Scalar} (he : scalarCode Γ e = some (c, k))
    (hd : scalarDepth e < dispatchFuel) (hdl : scalarDepth e < Lower.dispatchFuel)
    {σ : State} (henv : EnvOk Γ σ)
    {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env) (hv : VarsAgree Γ ctx) {fuel : Nat}
    (hf : scalarDepth e < fuel) (exp : Option Silmaril.Wasm.ValType) (st : Wax.Elab.St)
    (renv : Resolve.Env) (ls : Resolve.Labels) {s : Lower.LState} (hl : LocalsAgree Γ s renv) :
    ((Wax.Elab.value fuel ctx e exp).run env).run st = .ok ((c, k.core), st) ∧
      ∃ τ S', elabWith cfg (embedInstr l e) menv σ = .ok (τ, { σ with store := S' }) ∧
        ∀ info : TypeInfo, ∃ code,
          ((Lower.lowerWith lanes τ).run ⟨S', info⟩).run s = .ok (code, s) ∧
            codeCore renv ls code = some c := by
  obtain ⟨τ, S', hrun, hset, -⟩ := elabAt_scalar_settled cfg menv l he hd henv
  exact ⟨fragment_value_scalar env hv he hf exp st, τ, S', hrun, fun info =>
    full_lowerAt_scalar lanes ⟨S', info⟩ renv ls hl he (settled_typedAs info hset) hdl⟩

end Silmaril.Wasm.Wax.Full.Fragment
