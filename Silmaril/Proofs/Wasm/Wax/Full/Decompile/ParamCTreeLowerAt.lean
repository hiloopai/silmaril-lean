module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTreeLowerCompose

@[expose] public section

/-! # Proofs: `Task.lowerCTree` from the located driver and the per-body interface

* `preorder_ctcode`, `hrefs_c`, `hfun_c`: the constant-tree code `c.tcode` (`local.get`,
  `const`, `binOp`) has no type references and no `ref.func`.
* `out_ctree`: under the identity `remap` (`remap_bound`), the driver's output with body `c.tcode`
  and no locals is `ctreeLowered t c`.
* `lowerCTree_of`: every module `SameUpToLoc` `ctreeAst t c` is the located shell around a
  relocated body (`sameUpToLoc_boundModuleAst_iff`). There, `CTree.typedBody` (#9250) supplies
  the elaboration and typed-body lowering at the located context, and the located driver
  `lowerModule_boundModuleAstAt_of` (#9217) lowers the module. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerAtP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem preorder_ctcode {t : Silmaril.Wasm.IntType} : ∀ c : CTree t,
    Target.preorderList c.tcode = c.tcode ∧
    ∀ i ∈ c.tcode, (∃ x, i = .localGet x) ∨ (∃ k, i = .const k) ∨ (∃ op, i = .binOp op)
  | .param k => ⟨rfl, by simp [CTree.tcode]⟩
  | .lit b => ⟨rfl, by simp [CTree.tcode]⟩
  | .bin o a b => by
    obtain ⟨ha, ma⟩ := preorder_ctcode a
    obtain ⟨hb, mb⟩ := preorder_ctcode b
    refine ⟨?_, ?_⟩
    · simp only [CTree.tcode,
        Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.preorder_append, ha, hb]
      rfl
    · intro i hi
      simp only [CTree.tcode, List.mem_append, List.mem_singleton] at hi
      rcases hi with (h | h) | h
      · exact ma i h
      · exact mb i h
      · exact Or.inr (Or.inr ⟨_, h⟩)

theorem hrefs_c {t} (c : CTree t) : ∀ i ∈ Target.preorderList c.tcode, Lower.typeRefs i = [] := by
  rw [(preorder_ctcode c).1]; intro i hi
  rcases (preorder_ctcode c).2 i hi with ⟨x, rfl⟩ | ⟨k, rfl⟩ | ⟨op, rfl⟩ <;> rfl

theorem hfun_c {t} (c : CTree t) : Lower.refFuncs (Target.preorderList c.tcode) = [] := by
  unfold Lower.refFuncs
  rw [(preorder_ctcode c).1, List.filterMap_eq_nil_iff]; intro i hi
  rcases (preorder_ctcode c).2 i hi with ⟨x, rfl⟩ | ⟨k, rfl⟩ | ⟨op, rfl⟩ <;> rfl

theorem out_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ({ name := none, fields := [boundTypesField t (boundFieldCtx t [c.wax]).info.remap,
        boundFuncOut t (boundFieldCtx t [c.wax]).info.remap [] c.tcode] } : Target.Text.Module) =
      ctreeLowered t c := by
  have hid : (boundFieldCtx t [c.wax]).info.remap = id := funext (remap_bound t [c.wax])
  rw [hid]
  cases t <;> simp [boundTypesField, boundFuncOut, ctreeLowered, Lower.recType, Lower.index,
    Lower.funcType, treeSign, boundTypeT0, Convert.L, Located.noLoc, Convert.ident, funcName_zero,
    typeName_zero, Lower.subType, Lower.valType, Convert.numType, tval] <;> rfl

theorem lowerCTree_of (t : Silmaril.Wasm.IntType) (c : CTree t) (hd : c.toK.elabDepth ≤ 99998) :
    Task.lowerCTree t c := by
  intro p hp
  rw [ctreeAst_eq_bound] at hp
  obtain ⟨ls, bs, rfl, hbs⟩ := (sameUpToLoc_boundModuleAst_iff t [c.wax] p).mp hp
  rcases bs with _ | ⟨ib, _ | _⟩ <;> simp [relocInstrs] at hbs
  have hb : relocInstrs Loc.dummy [ib] = [c.wax] := by
    have := congrArg (relocInstr Loc.dummy) hbs
    rw [relocInstr_relocInstr, relocInstr_relocInstr, ← CTree.wax_toK,
      KTree.relocInstr_dummy_wax, CTree.wax_toK] at this
    simp [relocInstrs, this]
  obtain ⟨ti, store, hrun, hlow⟩ :=
    c.typedBody (Lower.funcRefsOf (boundModuleAstAt t ls [ib]) false)
    { boundEnvAt t ls with globals := [] } ib hb hd ls.fnField
    ⟨Convert.localName 0, ls.x0⟩ ⟨Convert.localName 1, ls.x1⟩ rfl rfl
  have hcode := hlow (boundL t)
    { (boundFieldCtxAt t ls [ib]).info with sideRemap := fun _ _ => none } (fun n => by
      show (boundFieldCtxAt t ls [ib]).info.remap n = n
      rw [remap_boundFieldCtxAt t ls [ib] [c.wax]]; exact remap_bound t [c.wax] n)
  have h := lowerModule_boundModuleAstAt_of t ls [ib] [ti] store [c.tcode]
    (Fragment.lowerEntry none (treeSign t).params) hrun
    (by rw [lanes_boundFieldCtxAt]; exact hcode)
    (by simpa using hrefs_c c)
    (by rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeP.entry_alloc]; simp)
    (by simpa using hfun_c c)
  rw [h, remap_boundFieldCtxAt t ls [ib] [c.wax]]
  have ha : (Fragment.lowerEntry none (treeSign t).params).allocated = [] := by cases t <;> rfl
  rw [ha]
  simpa using out_ctree t c

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerAtP
