module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerBridge
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSpaces
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTreeLowerCompose
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerCompose

@[expose] public section

/-! # Proofs: constant-tree bodies through the `KTree` elaboration and lowering -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerK

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

variable {t : Silmaril.Wasm.IntType}

theorem wax_toK (c : CTree t) : c.toK.wax = c.wax := by
  induction c with
  | param k => rfl
  | lit b => rfl
  | bin o a b iha ihb => simp only [CTree.toK, KTree.wax, CTree.wax, iha, ihb]

theorem tcode_toK (c : CTree t) : c.toK.tcode = c.tcode := by
  induction c with
  | param k => rfl
  | lit b => rfl
  | bin o a b iha ihb => simp only [CTree.toK, KTree.tcode, CTree.tcode, iha, ihb]

theorem callsOk_toK (c : CTree t) (ws : List Silmaril.Wasm.IntType) :
    c.toK.callsOk ws = true := by
  induction c with
  | param k => rfl
  | lit b => rfl
  | bin o a b iha ihb => simp only [CTree.toK, KTree.callsOk, iha, ihb, Bool.and_self]

/-- **The per-body interface.** A located constant-tree body elaborates, in any environment and
configuration, to one typed instruction. That instruction lowers to the tree's code, from the
`run` entry state, under any lanes and any identity-remap type information. -/
theorem typedBody (c : CTree t) (fr : List (String × String × Bool)) (fenv : ModuleEnv)
    (ib : Instr Loc) (hb : relocInstrs Loc.dummy [ib] = [c.wax])
    (hd : c.toK.elabDepth ≤ 99998) (loc : Loc) (x0 x1 : Ident)
    (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ ti store, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [ib] loc none) = .ok ([ti], store) ∧
      ∀ (L : GC.LEnv) (info : TypeInfo), (∀ n, info.remap n = n) →
        (([ti].mapM (lowerWith (lanesWith L))).run ⟨store, info⟩).run
            (Fragment.lowerEntry none (treeSign t).params) =
          .ok ([c.tcode], Fragment.lowerEntry none (treeSign t).params) := by
  have hdep := KTreesLowerBridge.depth_le_elabDepth c.toK
  have hrel : relocInstr Loc.dummy ib = c.toK.wax := by
    simp only [relocInstrs, List.cons.injEq, and_true] at hb
    rw [hb, wax_toK]
  have hsh : c.toK.Shaped ib :=
    KTree.shaped_of_reloc Loc.dummy c.toK ib (by rw [hrel, KTree.relocInstr_dummy_wax])
  have hh : c.toK.NoHints ib :=
    KTreesLowerBridge.noHints_of_reloc Loc.dummy hsh (by rw [hrel, KTree.relocInstr_dummy_wax])
  obtain ⟨st, hrun, hsz, hinv, -⟩ := KTree.elabFuncWith_shaped fr fenv []
    (fun j h => by simp at h) hsh (callsOk_toK c []) (by omega) loc x0 x1 hx0 hx1
  refine ⟨_, st, hrun, fun L info hremap => ?_⟩
  have hty := lowTyped_typedAt ⟨st, info⟩ 3 hinv hsh hh 3 le_rfl (by
    show 3 + _ ≤ st.nodes.size; omega)
  have e := lowerWith_lowTyped L ⟨st, info⟩ _ (lowerEntry_treeSign_lookup t) hremap hty
    (by simp only [Lower.dispatchFuel]; omega)
  rw [tcode_toK] at e
  exact ParamOpTreeCode.mapM_singleton _ _ _ _ _ e

/-! ## The decompiler's own module -/

theorem ast_eq (c : CTree t) : ctreeAst t c = boundModuleAst t [c.wax] := rfl

theorem remap_bound (ws : List (Instr Loc)) (n : String) :
    (boundFieldCtx t ws).info.remap n = n := by
  show ({ Lower.Reuse.top (boundModuleAst t ws) (Lower.Reuse.sigsOf (boundModuleAst t ws))
    with visibleSigs := none } : Lower.Reuse).remap n = n
  unfold Lower.Reuse.remap
  split
  · simp [Lower.Reuse.top, Lower.Reuse.entries, Lower.Reuse.sigsOf, boundModuleAst]
    split <;> rfl
  · rfl

theorem hrefs (c : CTree t) : ∀ i ∈ Target.preorderList c.tcode, Lower.typeRefs i = [] := by
  rw [← tcode_toK, KTreesSpaces.preorder_ktcode]
  intro i hi
  rcases KTreesSpaces.mem_ktcode c.toK i hi with
    ⟨x, rfl⟩ | ⟨k, rfl⟩ | ⟨op, rfl⟩ | ⟨j, rfl⟩ <;> rfl

theorem hfun (c : CTree t) : Lower.refFuncs (Target.preorderList c.tcode) = [] := by
  unfold Lower.refFuncs
  rw [← tcode_toK, KTreesSpaces.preorder_ktcode]
  exact KTreesSpaces.filterMap_ktcode c.toK _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP in
theorem out_eq (c : CTree t) (remap : String → String) (hremap : remap "t_0" = "t_0") :
    ({ name := none, fields := [boundTypesField t remap, boundFuncOut t remap [] c.tcode] } :
      Target.Text.Module) = ctreeLowered t c := by
  cases t <;> simp [boundTypesField, boundFuncOut, ctreeLowered, Lower.recType, Lower.index,
    Lower.funcType, treeSign, typeName_zero, funcName_zero, localName_zero', localName_one'] <;>
    refine ⟨?_, rfl, hremap, ?_⟩ <;>
    first
    | with_unfolding_all rfl
    | simp [Convert.L, Located.noLoc, Lower.valType, tval, Convert.numType, Convert.ident]

/-- **Production lowering of the decompiler's constant-tree AST.** -/
theorem lowerModule_ctreeAst (c : CTree t) (hd : c.toK.elabDepth ≤ 99998) :
    Lower.lowerModule (ctreeAst t c) = .ok (ctreeLowered t c) := by
  have hb : relocInstrs Loc.dummy [c.wax] = [c.wax] := by
    simp only [relocInstrs]; rw [← wax_toK, KTree.relocInstr_dummy_wax]
  obtain ⟨ti, store, hel, hlow⟩ :=
    typedBody c (Lower.funcRefsOf (boundModuleAst t [c.wax]) false)
      { boundEnv t with globals := [] } c.wax hb hd Loc.dummy
      (Convert.ident (Convert.localName 0)) (Convert.ident (Convert.localName 1)) rfl rfl
  have hcode := hlow (boundL t)
    { (boundFieldCtx t [c.wax]).info with sideRemap := fun _ _ => none } (remap_bound [c.wax])
  rw [ast_eq]
  have h := lowerModule_boundModuleAst_of t [c.wax] [ti] store [c.tcode]
    (Fragment.lowerEntry none (treeSign t).params) hel hcode
    (by simpa using hrefs c) (by rw [TreeLowerComposeP.entry_alloc]; simp)
    (by simpa using hfun c)
  rw [h, TreeLowerComposeP.entry_alloc]
  simp only [List.reverse_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact congrArg (Except.ok (ε := String)) (out_eq c _ (remap_bound (t := t) [c.wax] "t_0"))

theorem compileCore_ctreeAst (c : CTree t) (hd : c.toK.elabDepth ≤ 99998) :
    RoundTrip.compileCore (ctreeAst t c) = .ok (treeMod t c.code) := by
  rw [compileCore_eq, lowerModule_ctreeAst c hd]
  exact resolveToCore_ctreeLowered t c

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerK
