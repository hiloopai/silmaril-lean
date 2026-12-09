module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.FunctionLowering.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarSequence
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarTyping
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarChecked
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarFunction

/-! # Proofs: scalar `set` statements

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Set.Thms` for the statements.

* `elab_set_scalar`: `elabAt` on `x = v` unfolded. It resolves the local (`resolve_local`),
  checks `v` against its settled type (`elabChecked_scalar_settled`), and checks the value cell
  (`checkWith_numeric`).
* `frag_stmt_set`: the fragment's `stmt` on `x = v`: `lookupVar`, then `value`, then
  `expectSub` on equal types, then `local.set`.
* `lower_set`: the lowering's `set` arm, with `localSet_core` for the resolution.
-/

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs.Set

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Fragment.Proofs.Seq

theorem resolve_local {Γ : ScalarLocals} {σ : State} (henv : EnvOk Γ σ) {x : String} {i : Nat}
    {k : Scalar} (hx : Γ x = some (i, k)) (l : Loc) (env : ModuleEnv) :
    ∃ li, resolveVariable (ident l x) env σ = .ok (.local_ li, σ) ∧ CellTy σ.store li.cell k ∧
      σ.locals.lookup x = some li := by
  obtain ⟨li, hli, hc, -⟩ := henv x i k hx
  refine ⟨li, ?_, hc, hli⟩
  simp only [resolveVariable, ident, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, hli, pure, ReaderT.pure,
    StateT.pure, Except.pure]

/-- A `set` of a scalar local, in synthesis: only the store (framed) and `uninit` change. -/
theorem elab_set_scalar (fr : List (String × String × Bool)) (cd : Bool) (Γ : ScalarLocals)
    (l : Loc) {x : String} {i : Nat} {k : Scalar} (hx : Γ x = some (i, k)) {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k' : Scalar} (he : scalarCode Γ e = some (c, k')) {m : Nat}
    (hm : scalarDepth e < m) (env : ModuleEnv) {σ σ' : State} {τ : TypedInstr}
    (henv : EnvOk Γ σ)
    (h : elabAt (configWith fr cd) (m + 1 + 1) (embedInstr l (.set x none e)) env σ = .ok (τ, σ')) :
    ∃ li τv S', σ.locals.lookup x = some li ∧
      σ' = { σ with store := S', uninit := σ.uninit.erase li.cell } ∧
      τ = .mk (.set (ident l x) none τv) (annot #[] l) {} ∧ Settled S' Γ e τv ∧
      Frame σ.store S' := by
  have hd : (embedInstr l (.set x none e)).desc = .set (ident l x) none (embedInstr l e) := rfl
  simp only [elabAt, elabDescWith] at h
  rw [hd] at h
  obtain ⟨li, hres, ⟨al, hcell⟩, hli⟩ := resolve_local henv hx l env
  obtain ⟨v, σ1, h1, h⟩ := bind_ok (x := resolveVariable (ident l x)) h
  rw [hres] at h1; cases h1
  simp only at h
  obtain ⟨g, σ2, h2, h⟩ := bind_ok h
  have hg : getT li.cell env σ = .ok (σ.store.get li.cell, σ) := rfl
  rw [hg, hcell] at h2; cases h2
  simp only at h
  obtain ⟨tg, σ3, h3, h⟩ := bind_ok h
  cases h3
  simp only [Option.isNone_none, ite_true] at h
  obtain ⟨τv, σ4, h4, h⟩ := bind_ok h
  obtain ⟨S', rfl, hset, hF⟩ :=
    Proofs.Function.elabChecked_scalar_settled fr cd Γ l he hm _ env henv h4
  obtain ⟨cell, hcells, hcellty⟩ := Proofs.Checked.settled_nodeOk hset c k' he
  obtain ⟨u, σ5, h5, h⟩ := bind_ok h
  have hone : one τv env { σ with store := S' } = .ok (cell, { σ with store := S' }) := by
    simp only [one, hcells]; rfl
  rw [hone] at h5; cases h5
  obtain ⟨v2, σ6, h6, h⟩ := bind_ok h
  have hres2 : resolveVariable (ident l x) env { σ with store := S' } =
      .ok (.local_ li, { σ with store := S' }) := by
    simp only [resolveVariable, ident, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, hli, pure,
      ReaderT.pure, StateT.pure, Except.pure]
  rw [hres2] at h6; cases h6
  obtain ⟨u2, σ7, h7, h⟩ := bind_ok h
  cases h7
  obtain ⟨u3, σ8, h8, h⟩ := bind_ok h
  have e8 := Fragment.checkWith_numeric _ _ _ env hcellty h8
  subst e8
  cases h
  exact ⟨li, τv, S', hli, rfl, rfl, hset, hF⟩
/-- The fragment's `x = v` on a scalar local: the value's code, then `local.set`. -/
theorem frag_stmt_set {Γ : ScalarLocals} {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env)
    (hv : VarsAgree Γ ctx) {x : String} {i : Nat} {k : Scalar} (hx : Γ x = some (i, k))
    (hi : i < 2 ^ 32) {v : Wax.Instr} {c : List Silmaril.Wasm.Instr}
    (he : scalarCode Γ v = some (c, k)) {fuel : Nat} (hf : scalarDepth v < fuel)
    (exp : Option (List Silmaril.Wasm.ValType)) (st : Wax.Elab.St) :
    ((Wax.Elab.stmt (fuel + 1) ctx (.set x none v) exp).run env).run st =
      .ok ((c ++ [.localSet ⟨⟨i, hi⟩⟩], [], false), st) := by
  have hl := hv x i k hx
  have hval := fragment_value_scalar env hv he hf (some k.core) st
  rw [Wax.Elab.stmt]
  simp only [ReaderT.run, StateT.run] at hval ⊢
  simp only [Wax.Elab.lookupVar, hl, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, Bool.not_true, Bool.false_eq_true, ite_false, hval,
    Wax.Elab.expectSub, Wax.Elab.valSub, beq_self_eq_true, ite_true, Wax.Elab.setCode,
    Wax.Elab.idx, Idx.ofNat?, hi, dite_true]
theorem localSet_core (renv : Resolve.Env) (ls : Resolve.Labels) (w : String) (i : Nat)
    (hi : i < 2 ^ 32) (hr : renv.locals.resolve "local" (.id w) = .ok i) :
    fullInstrCore renv ls (.localSet (.id w)) = some (.localSet ⟨⟨i, hi⟩⟩) := by
  simp [fullInstrCore, Resolve.plain, hr, Bridge.toCoreInstr, Bridge.toCoreIdx, hi]
  rfl

/-- The full lowering of a scalar `set` tree: the value's code, then `local.set` of the local's
Wasm name, which resolves to the fragment's index. -/
theorem lower_set (lanes : List Lower.LowerLane) (T : Typing) {Γ : ScalarLocals}
    (renv : Resolve.Env) (ls : Resolve.Labels) {s : Lower.LState} (hl : LocalsAgree Γ s renv)
    {x : String} {i : Nat} {k : Scalar} (hx : Γ x = some (i, k)) (hi : i < 2 ^ 32)
    {v : Wax.Instr} {c : List Silmaril.Wasm.Instr} (he : scalarCode Γ v = some (c, k))
    {τv : TypedInstr} (ht : TypedAs T Γ v τv) {n : Nat} (hn : scalarDepth v < n) (l : Loc)
    (ann : Annot) :
    ∃ code, ((Lower.lowerAt lanes (n + 1) (.mk (.set ⟨x, l⟩ none τv) ann {})).run T).run s =
        .ok (code, s) ∧ codeCore renv ls code = some (c ++ [.localSet ⟨⟨i, hi⟩⟩]) := by
  obtain ⟨w, hw, hr⟩ := hl x i k hx
  obtain ⟨cv, hrv, hcv⟩ := full_lowerAt_scalar lanes T renv ls hl he ht hn
  refine ⟨cv ++ [.localSet (.id w)], ?_, ?_⟩
  · simp only [ReaderT.run, StateT.run] at hrv ⊢
    simp [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints, read, readThe,
      MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, bind,
      ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, liftM,
      monadLift, MonadLift.monadLift, Lower.attachHintsLast, Lower.Hints.isEmpty, hrv, hw]
    rfl
  · simp [codeCore, List.mapM_append] at hcv ⊢
    simp [hcv, localSet_core renv ls w i hi hr]
/-- Erasing a cell from `uninit` keeps `EnvOk`. -/
theorem envOk_erase {Γ : ScalarLocals} {σ : State} (h : EnvOk Γ σ) (S' : Store) (c : Cell)
    (hF : Frame σ.store S') : EnvOk Γ { σ with store := S', uninit := σ.uninit.erase c } := by
  intro y i k hy
  obtain ⟨li, h1, h2, h3⟩ := h y i k hy
  exact ⟨li, h1, Proofs.UF.cellTy_frame h2 hF, fun hm => h3 (List.mem_of_mem_erase hm)⟩

/-- **A scalar `set` commutes.** -/
theorem scalar_set_commutes (fr : List (String × String × Bool)) (cd : Bool)
    (lanes : List Lower.LowerLane) {Γ : ScalarLocals} (l : Loc) {x : String} {i : Nat}
    {k : Scalar} (hx : Γ x = some (i, k)) (hi : i < 2 ^ 32) {v : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} (he : scalarCode Γ v = some (c, k)) {m : Nat}
    (hm : scalarDepth v < m) (hml : scalarDepth v + 1 < Lower.dispatchFuel)
    -- The fragment.
    {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env) (hv : VarsAgree Γ ctx)
    (exp : Option (List Silmaril.Wasm.ValType)) (st : Wax.Elab.St)
    -- The full elaboration, from a scope satisfying `EnvOk`.
    (menv : ModuleEnv) {σ σ' : State} {τ : TypedInstr} (henv : EnvOk Γ σ)
    (h : elabAt (configWith fr cd) (m + 1 + 1) (embedInstr l (.set x none v)) menv σ =
      .ok (τ, σ'))
    -- The lowering.
    (info : TypeInfo) (renv : Resolve.Env) (ls : Resolve.Labels) {s : Lower.LState}
    (hl : LocalsAgree Γ s renv) :
    ((Wax.Elab.stmt (m + 1) ctx (.set x none v) exp).run env).run st =
        .ok ((c ++ [.localSet ⟨⟨i, hi⟩⟩], [], false), st) ∧
      EnvOk Γ σ' ∧ Frame σ.store σ'.store ∧
      ∃ code, ((Lower.lowerWith lanes τ).run ⟨σ'.store, info⟩).run s = .ok (code, s) ∧
        codeCore renv ls code = some (c ++ [.localSet ⟨⟨i, hi⟩⟩]) := by
  obtain ⟨li, τv, S', -, rfl, rfl, hset, hF⟩ := elab_set_scalar fr cd Γ l hx he hm menv henv h
  refine ⟨frag_stmt_set env hv hx hi he hm exp st, envOk_erase henv S' li.cell hF, hF, ?_⟩
  have hd : Lower.dispatchFuel = (Lower.dispatchFuel - 1) + 1 := by
    have : Lower.dispatchFuel = 100000 := rfl
    omega
  unfold Lower.lowerWith
  rw [hd]
  exact lower_set lanes ⟨S', info⟩ renv ls hl hx hi he (Fragment.settled_typedAs info hset)
    (by have : Lower.dispatchFuel = 100000 := rfl; omega) (ident l x).loc _

end Silmaril.Wasm.Wax.Full.Fragment.Proofs.Set
