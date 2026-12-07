module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwResolve
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedInt.Thms

@[expose] public section

/-! # Proofs: the operator-tree instance of the conditional lowering driver

`lowerModule_treeAst_of` applies the driver's parameter-write instance `lowerModule_pw_of` with no
writes. Its body-lowering premise is discharged by the merged typed-body lowering theorem
`mapM_typedAt_entry_code` (`OpTreeCode`): the code is `[e.tcode t]` and the final state is the
unchanged entry state, which allocates nothing (`entry_alloc`). The write-free AST and target are
the operator-tree lane's (`ast_pw_nil`, `pwLowered_nil`).

`noHints_wax` shows the decompiler's tree carries no hints, and `OpTree.shaped_wax` gives its
shape, so the source-side premises are discharged at `i = e.wax` for trees without rotations. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

theorem wax_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ((pwStmts [] e).map fun s => (s.toB).wax t) = [e.wax] := by
  rfl

theorem entry_alloc (t : Silmaril.Wasm.IntType) :
    (Fragment.lowerEntry none (treeSign t).params).allocated = [] := by
  cases t <;> rfl

theorem lowerModule_treeAst_of (t : Silmaril.Wasm.IntType) (e : OpTree) (i : Instr Loc) (c : Nat)
    (store : Elab.Store)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t [e.wax]).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results [e.wax] Loc.dummy none) = .ok ([e.typedAt i c], store))
    (hd : e.depth < Lower.dispatchFuel) (hs : e.Shaped i)
    (hty : e.TypedInt ⟨store, { (boundFieldCtx t [e.wax]).info with
      sideRemap := fun _ _ => none }⟩ t i c)
    (hh : e.NoHints i) :
    Lower.lowerModule (treeAst t e) = .ok (treeLowered t e) := by
  have h := lowerModule_pw_of t [] e [e.typedAt i c] store [e.tcode t]
    (Fragment.lowerEntry none (treeSign t).params)
    (by rw [wax_tree]; exact hel)
    (by rw [wax_tree]; exact mapM_typedAt_entry_code _ _ t e i c hd hs hty hh)
    (by simp [pwTcode]) (entry_alloc t)
  rw [pwLowered_nil, PwResolveP.ast_pw_nil] at h
  exact h

theorem noHints_wax : ∀ e : OpTree, e.NoRot → e.NoHints e.wax
  | .param k, _ => rfl
  | .bin o a b, ⟨h1, h2, ha, hb⟩ => by
    have hA := noHints_wax a ha
    have hB := noHints_wax b hb
    cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 |
      exact ⟨rfl, hA, hB⟩

theorem lowerModule_treeAst_wax_of (t : Silmaril.Wasm.IntType) (e : OpTree) (c : Nat)
    (store : Elab.Store) (hr : e.NoRot)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t [e.wax]).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results [e.wax] Loc.dummy none) = .ok ([e.typedAt e.wax c], store))
    (hd : e.depth < Lower.dispatchFuel)
    (hty : e.TypedInt ⟨store, { (boundFieldCtx t [e.wax]).info with
      sideRemap := fun _ _ => none }⟩ t e.wax c) :
    Lower.lowerModule (treeAst t e) = .ok (treeLowered t e) :=
  lowerModule_treeAst_of t e e.wax c store hel hd (OpTree.shaped_wax e hr) hty (noHints_wax e hr)

theorem compileCore_treeAst_of (t : Silmaril.Wasm.IntType) (e : OpTree) (c : Nat)
    (store : Elab.Store) (hr : e.NoRot)
    (hel : Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t [e.wax]).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results [e.wax] Loc.dummy none) = .ok ([e.typedAt e.wax c], store))
    (hd : e.depth < Lower.dispatchFuel)
    (hty : e.TypedInt ⟨store, { (boundFieldCtx t [e.wax]).info with
      sideRemap := fun _ _ => none }⟩ t e.wax c) :
    RoundTrip.compileCore (treeAst t e) = .ok (treeMod t (e.code t)) := by
  rw [compileCore_eq, lowerModule_treeAst_wax_of t e c store hr hel hd hty]
  exact resolveToCore_treeLowered t e

theorem lowerModule_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) :
    Lower.lowerModule (treeAst t e) = .ok (treeLowered t e) := by
  obtain ⟨st, hrun, hsize, hinv, _⟩ :=
    elabFuncWith_shaped (boundFieldCtx t [e.wax]).cfg { boundEnv t with globals := [] } t
      (OpTree.shaped_wax e hr) hd Loc.dummy (Convert.ident (Convert.localName 0))
      (Convert.ident (Convert.localName 1)) rfl rfl
  exact lowerModule_treeAst_wax_of t e 3 st hr hrun (by unfold Lower.dispatchFuel; omega)
    (typedInt_of_storeInv _ t 3 e e.wax 3 (OpTree.shaped_wax e hr) hinv (le_refl _)
      (by simp [hsize]))

theorem compileCore_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) :
    RoundTrip.compileCore (treeAst t e) = .ok (treeMod t (e.code t)) := by
  rw [compileCore_eq, lowerModule_treeAst t e hr hd]
  exact resolveToCore_treeLowered t e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP
