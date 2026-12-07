module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstGetElab.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem firstPass_cfg (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerFields { C with globalsOnly := true } (gConstAstAt b ls gl) { env := E } =
      .ok (gConstPrefixState b C E) :=
  firstPass b ls gl C E hforms ⟨.neg, ls.lop⟩ ⟨#[0], ls.lo⟩ ⟨#[0], ls.li⟩ {} {} gConstInitState
    (by rw [hcfg]; exact elabChecked_intLitAt fr cd b _ _ _ E) rfl rfl
    (valType_typedIntLeaf C.info b _ _)

theorem secondPass_cfg (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool) (L : GC.LEnv)
    (hcfg : C.cfg = configWith fr cd) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hforms : C.opts.collectForms = false) (hE : E.globals.lookup "g_0" = none) :
    lowerFields C (gConstAstAt b ls gl) { env := E } = .ok (gConstFieldsState b gl C E) := by
  rw [secondPass b ls gl C E hforms ⟨.neg, ls.lop⟩ ⟨#[0], ls.lo⟩ ⟨#[0], ls.li⟩ {} {}
      gConstInitState (by rw [hcfg]; exact elabChecked_intLitAt fr cd b _ _ _ E) rfl rfl
      (valType_typedIntLeaf C.info b _ _),
    lowerLocatedRec_gConstAstAt_func_noOwner_of_global ls gl _ C L hL hown hg hforms false
      (gConstPrefix_lookup b C E hE)]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses
