module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Thms

@[expose] public section

/-! # Proofs: the operator-tree template's globals in the driver context

The globals pass is unfolded through production `lowerField`. The type field changes only
`out` and `prov`, and `globalsOnly` skips the function body. The equality then reduces to
`E.globals ++ E.globals.filter (· ∉ E.globals) = E.globals`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeGlobals

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower

theorem lowerFields_globals_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) (C : FieldCtx)
    (E : Elab.ModuleEnv) (pre : FieldState) (hg : C.globalsOnly = true)
    (h : lowerFields C (treeAst t e) { env := E } = .ok pre) :
    pre.defined = [] ∧ pre.env = E := by
  simp only [treeAst, treeField, lowerFields, lowerFieldsRec, lowerLocatedRec,
    Convert.L, Located.noLoc,
    bind_pure] at h
  simp only [lowerField] at h
  simp [hg] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem treeAst_driver_globals (t : Silmaril.Wasm.IntType) (e : OpTree) (C : FieldCtx)
    (E : Elab.ModuleEnv) (pre : FieldState)
    (hpre : lowerFields { C with globalsOnly := true } (treeAst t e) { env := E } = .ok pre)
    (hscope : C.scopeImports = E.globals) :
    rollingGlobals C.scopeImports C.selection pre.defined =
      E.globals ++ pre.env.globals.filter fun (g, _, _) => !(E.globals.any (·.1 == g)) := by
  obtain ⟨hd, he⟩ := lowerFields_globals_treeAst t e _ E pre rfl hpre
  rw [hd, he, hscope, rollingGlobals]
  simp only [List.filter_nil, List.map_nil, List.append_nil]
  have hnil : E.globals.filter (fun x => !E.globals.any fun y => y.1 == x.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq]
    exact ⟨x, hx, rfl⟩
  rw [hnil, List.append_nil]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeGlobals
