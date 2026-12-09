module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerAt
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerCompose
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTreeLowerCompose
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreeSource

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: `Task.lowerPw` through the located driver

See `Silmaril.Wasm.Wax.Full.Decompile.Param.PwLowerAt.Thms` for the statement and the proof outline.
`body_of_reloc` splits a body relocation-equal to the decompiled body into the writes and the
value. `lowerPw_of` then follows `BoundLowerAt.lowerTree_of`, with `elabFuncWith_pw` and
`mapM_pw_code` in place of the single-tree witnesses. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwLowerAt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The decompiled body: each write, then the value. -/
theorem pwBody_eq (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    (pwStmts ws e).map (fun s => (s.toB).wax t) =
      ws.map (fun w => (GStmt.setTree w.1.val w.2).toB.wax t) ++ [e.wax] := by
  simp [pwStmts, GStmt.toB, BStmt.wax]

/-- A body relocation-equal to the decompiled body is the writes, then the value. -/
theorem body_of_reloc (t : Silmaril.Wasm.IntType) (e : OpTree) (he : e.NoRot) :
    ∀ (ws : List (Fin 2 × OpTree)) (bs : List (Instr Loc)), (∀ w ∈ ws, w.2.NoRot) →
      relocInstrs ⟨0, 0⟩ bs =
        relocInstrs ⟨0, 0⟩
          (ws.map (fun w => (GStmt.setTree w.1.val w.2).toB.wax t) ++ [e.wax]) →
      ∃ js i, bs = js ++ [i] ∧ List.Forall₂ PwSetReady ws js ∧
        relocInstr ⟨0, 0⟩ i = relocInstr ⟨0, 0⟩ e.wax
  | [], bs, _, h => by
    rcases bs with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at h
    exact ⟨[], i, rfl, .nil, h⟩
  | w :: ws, bs, hw, h => by
    rcases bs with _ | ⟨b, bs⟩
    · simp [relocInstrs] at h
    · simp only [List.map_cons, List.cons_append, relocInstrs, List.cons.injEq] at h
      obtain ⟨js, i, rfl, hjs, hi⟩ :=
        body_of_reloc t e he ws bs (fun w' hw' => hw w' (by simp [hw'])) h.2
      exact ⟨b :: js, i, rfl,
        .cons (pwSetReady_of_reloc _ t w (hw w (by simp)) b h.1) hjs, hi⟩

theorem flatten_pw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    (ws.map (fun w => w.2.tcode t ++
        [(.localSet (.id (Convert.localName w.1.val)) : Target.TInstr)]) ++
      [e.tcode t]).flatten = pwTcode t ws e := by
  simp [pwTcode, List.flatten_append, List.flatMap]

/-- **`Task.lowerPw`** for rotation-free writes and value within the production fuel. -/
theorem lowerPw_of (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hwr : ∀ w ∈ ws, w.2.NoRot) (hwd : ∀ w ∈ ws, w.2.depth ≤ 99997) (hr : e.NoRot)
    (hd : e.depth ≤ 99999) : Task.lowerPw t ws e := by
  intro p hp
  rw [Param.XTreeSourceP.ast_pw] at hp
  obtain ⟨ls, bs, rfl, hbs⟩ := (sameUpToLoc_boundModuleAst_iff t _ p).mp hp
  rw [pwBody_eq] at hbs
  obtain ⟨js, i, rfl, hjs, hi⟩ := body_of_reloc t e hr ws bs hwr hbs
  have hsh := OpTree.shaped_of_reloc _ e hr i hi
  obtain ⟨st, hrun, hsz, hinv, -⟩ :=
    elabFuncWith_pw _ false { boundEnvAt t ls with globals := [] } t
      (hjs.imp fun _ _ h => h.setShaped) hwd hsh hd ls.fnField
      ⟨Convert.localName 0, ls.x0⟩ ⟨Convert.localName 1, ls.x1⟩ rfl rfl
  have hcode := mapM_pw_code (boundFieldCtxAt t ls (js ++ [i])).lanes st
    { (boundFieldCtxAt t ls (js ++ [i])).info with sideRemap := fun _ _ => none } t hjs
    (fun w hw => by have := hwd w hw; omega) hsh (noHints_of_reloc _ e i hr hi)
    (by unfold Lower.dispatchFuel; omega) 3 3 (le_refl 3) hinv (by omega)
  have h := lowerModule_boundModuleAstAt_of t ls (js ++ [i]) _ st _
    (Fragment.lowerEntry none (treeSign t).params) hrun hcode
    (by rw [flatten_pw]; exact Param.BoundLowerComposeP.hrefs_pw t ws e)
    (by rw [Param.TreeLowerComposeP.entry_alloc]; simp)
    (by rw [flatten_pw]; exact Param.BoundLowerComposeP.hfun_pw t ws e)
  rw [h, Param.TreeLowerComposeP.entry_alloc,
    remap_boundFieldCtxAt t ls (js ++ [i]) ((pwStmts ws e).map fun s => (s.toB).wax t),
    flatten_pw]
  exact congrArg Except.ok
    (Param.BoundLowerComposeP.out_pw t _ (Param.BoundLowerComposeP.remap_t0 t _) ws e)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwLowerAt
