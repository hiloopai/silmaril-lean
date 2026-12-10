module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.FunctionLowering.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarSet

@[expose] public section

/-! # Scalar `set` statements

The statement `x = v` (no compound operator), where `x` is a scalar local of `Γ` at index `i`
and type `k`, and `v` is a scalar expression of the same type `k`.

* `elab_set_scalar`: the production elaborator, in synthesis, returns a `set` node over a
  `Settled` value tree, with no result cells. Only the store (framed) and `uninit` (the local is
  initialized) change. `envOk_erase`: `EnvOk` is kept.
* `frag_stmt_set`: the fragment's `stmt` emits the value's code, then `local.set i`.
* `lower_set`: the full lowering of such a tree emits the value's code, then `local.set` of the
  local's Wasm name, which resolves to `i`.
* `scalar_set_commutes`: the three combined, for one statement.

A trailing `set` is never checked against a result (`classifyTrailing` is `false`), so synthesis
is the production path. Sequences mixing expression statements and `set`, and function-level
commutation over them, are the next step (`docs/projects/wasm/wasm-wax-fragment-inclusion.md`).
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- `x = v` on a scalar local, in synthesis, with the production configuration. -/
theorem elab_set_scalar (fr : List (String × String × Bool)) (cd : Bool) (Γ : ScalarLocals)
    (l : Loc) {x : String} {i : Nat} {k : Scalar} (hx : Γ x = some (i, k)) {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k' : Scalar} (he : scalarCode Γ e = some (c, k')) {m : Nat}
    (hm : scalarDepth e < m) (env : ModuleEnv) {σ σ' : State} {τ : TypedInstr}
    (henv : EnvOk Γ σ)
    (h : elabAt (configWith fr cd) (m + 1 + 1) (embedInstr l (.set x none e)) env σ =
      .ok (τ, σ')) :
    ∃ li τv S', σ.locals.lookup x = some li ∧
      σ' = { σ with store := S', uninit := σ.uninit.erase li.cell } ∧
      τ = .mk (.set (ident l x) none τv) (annot #[] l) {} ∧ Settled S' Γ e τv ∧
      Frame σ.store S' :=
  Proofs.Set.elab_set_scalar fr cd Γ l hx he hm env henv h

/-- Initializing a local (`uninit.erase`) and framing the store keep `EnvOk`. -/
theorem envOk_erase {Γ : ScalarLocals} {σ : State} (h : EnvOk Γ σ) (S' : Store) (c : Cell)
    (hF : Frame σ.store S') : EnvOk Γ { σ with store := S', uninit := σ.uninit.erase c } :=
  Proofs.Set.envOk_erase h S' c hF

/-- The fragment's `x = v`: the value's code, then `local.set`. -/
theorem frag_stmt_set {Γ : ScalarLocals} {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env)
    (hv : VarsAgree Γ ctx) {x : String} {i : Nat} {k : Scalar} (hx : Γ x = some (i, k))
    (hi : i < 2 ^ 32) {v : Wax.Instr} {c : List Silmaril.Wasm.Instr}
    (he : scalarCode Γ v = some (c, k)) {fuel : Nat} (hf : scalarDepth v < fuel)
    (exp : Option (List Silmaril.Wasm.ValType)) (st : Wax.Elab.St) :
    ((Wax.Elab.stmt (fuel + 1) ctx (.set x none v) exp).run env).run st =
      .ok ((c ++ [.localSet ⟨⟨i, hi⟩⟩], [], false), st) :=
  Proofs.Set.frag_stmt_set env hv hx hi he hf exp st

/-- The full lowering of a scalar `set` tree resolves to the value's code, then `local.set i`. -/
theorem lower_set (lanes : List Lower.LowerLane) (T : Typing) {Γ : ScalarLocals}
    (renv : Resolve.Env) (ls : Resolve.Labels) {s : Lower.LState} (hl : LocalsAgree Γ s renv)
    {x : String} {i : Nat} {k : Scalar} (hx : Γ x = some (i, k)) (hi : i < 2 ^ 32)
    {v : Wax.Instr} {c : List Silmaril.Wasm.Instr} (he : scalarCode Γ v = some (c, k))
    {τv : TypedInstr} (ht : TypedAs T Γ v τv) {n : Nat} (hn : scalarDepth v < n) (l : Loc)
    (ann : Annot) :
    ∃ code, ((Lower.lowerAt lanes (n + 1) (.mk (.set ⟨x, l⟩ none τv) ann {})).run T).run s =
        .ok (code, s) ∧ codeCore renv ls code = some (c ++ [.localSet ⟨⟨i, hi⟩⟩]) :=
  Proofs.Set.lower_set lanes T renv ls hl hx hi he ht hn l ann

/-- **A scalar `set` commutes.** The fragment's code for `x = v` equals the resolved code of the
production full elaborator followed by the full lowering. The elaboration keeps `EnvOk` and
frames the store. -/
theorem scalar_set_commutes (fr : List (String × String × Bool)) (cd : Bool)
    (lanes : List Lower.LowerLane) {Γ : ScalarLocals} (l : Loc) {x : String} {i : Nat}
    {k : Scalar} (hx : Γ x = some (i, k)) (hi : i < 2 ^ 32) {v : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} (he : scalarCode Γ v = some (c, k)) {m : Nat}
    (hm : scalarDepth v < m) (hml : scalarDepth v + 1 < Lower.dispatchFuel)
    {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env) (hv : VarsAgree Γ ctx)
    (exp : Option (List Silmaril.Wasm.ValType)) (st : Wax.Elab.St)
    (menv : ModuleEnv) {σ σ' : State} {τ : TypedInstr} (henv : EnvOk Γ σ)
    (h : elabAt (configWith fr cd) (m + 1 + 1) (embedInstr l (.set x none v)) menv σ =
      .ok (τ, σ'))
    (info : TypeInfo) (renv : Resolve.Env) (ls : Resolve.Labels) {s : Lower.LState}
    (hl : LocalsAgree Γ s renv) :
    ((Wax.Elab.stmt (m + 1) ctx (.set x none v) exp).run env).run st =
        .ok ((c ++ [.localSet ⟨⟨i, hi⟩⟩], [], false), st) ∧
      EnvOk Γ σ' ∧ Frame σ.store σ'.store ∧
      ∃ code, ((Lower.lowerWith lanes τ).run ⟨σ'.store, info⟩).run s = .ok (code, s) ∧
        codeCore renv ls code = some (c ++ [.localSet ⟨⟨i, hi⟩⟩]) :=
  Proofs.Set.scalar_set_commutes fr cd lanes l hx hi he hm hml env hv exp st menv henv h info
    renv ls hl

end Silmaril.Wasm.Wax.Full.Fragment
