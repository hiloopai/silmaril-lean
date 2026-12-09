module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64Lower

@[expose] public section

/-! # Production lowering and resolve of the located `i64` constant-global module

The `i64` companions of `GlobalConstInitElab`, `GlobalConstGetElab`, `GlobalConstFieldPasses`,
`GlobalConstModule` and `GlobalConstResolve`, for every `b : BitVec 64` and independent
locations `ls`, `gl`, with no premise beyond the field context's own shape:

* `elabChecked_intLitAt64`: production checked elaboration of the located initializer against
  `i64`, from the empty state, returns the typed literal on cell `0` settled to `i64`. Unlike
  `i32`, a magnitude above `0xFFFFFFFF` is a `.largeInt` literal; `check` settles it to `i64`
  in the same way;
* `elabFuncWith_get_global_i64`: production `elabFuncWith cfg [] [.i64] [get x]` reads an
  `i64` global;
* `lowerField_global_i64`: the production `.global` step for an `i64` annotation (the
  `i32` lane's `GlobalStep.lowerField_global_i32`, at `i64`);
* `firstPass_gConstI64`, `secondPass_gConstI64`: the two production field passes;
* `lowerModuleAll_gConstI64AstAt`, `lowerModule_gConstI64AstAt`: production lowering returns
  `gConstI64Lowered (intSpelling b)`;
* `resolveToCore_gConstI64Lowered_intSpelling`: production resolve and Core projection return
  `gConstI64 b`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

/-- Checked elaboration of the located `i64` initializer, every `b`, both signs. -/
theorem elabChecked_intLitAt64 (fr : List (String × String × Bool)) (cd : Bool) (b : BitVec 64)
    (lo lop li : Loc) (env : ModuleEnv) :
    ((elabCheckedWith (configWith fr cd) ⟨.i64, none⟩ (intLitAt64 b lo lop li)).run env).run {} =
      .ok (typedI64Inner b ⟨.neg, lop⟩ ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}, gConstI64InitState) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.checked_intLitAt64 fr cd b lo lop li env

/-- Under that state, the literal's `.int` node has value type `i64`. -/
theorem valType_typedI64Leaf_init (info : TypeInfo) (b : BitVec 64) (lo li : Loc) :
    Typing.valType? ⟨gConstI64InitState.store, info⟩
      (typedI64Leaf b ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}) = some .i64 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.valType_leaf info b lo li

/-- The function `() → i64` whose body reads an `i64` global. -/
theorem elabFuncWith_get_global_i64 (cfg : Config) (env : ModuleEnv) (lf : Loc) (x : Ident)
    (loc : Loc) (hints : Hints) (m : Bool) (hg : env.globals.lookup x.desc = some (m, .i64)) :
    Elab.run env (elabFuncWith cfg [] [.i64] [.mk (.get x) loc hints] lf none) =
      .ok ([.mk (.get x) ⟨#[1], loc⟩ hints], gConstI64Store) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.elabFuncWith_get_global cfg env lf x
    loc hints m hg

/-- The production `.global` step on a global annotated `i64`, with no attributes. -/
theorem lowerField_global_i64 (f : Located (ModuleField Loc)) (l : Loc) (n : Ident) (m : Bool)
    (init : Instr Loc) (st : FieldState) (C : FieldCtx)
    (hcond : C.opts.owners = none ∨ Conditions.instrItems init = [])
    (hforms : C.opts.collectForms = false)
    (j : TypedInstr) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i64, none⟩ init).run st.env).run {} = .ok (j, s1))
    (hconst : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun (g, m, _) => (g, m)) j =
      .ok ())
    (code : List Target.TInstr) (ls : LState)
    (hlow : ((lowerWith C.lanes j).run ⟨s1.store, C.info⟩).run {} = .ok (code, ls)) :
    lowerField f l (.global n m (some .i64) init []) st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [(n.desc, m, .i64)] }
        defined := st.defined ++ [((n.desc, m, .i64), C.path)]
        out := st.out ++ [.global (some n.desc) (globalType C.info.remap m .i64) code []]
        prov := st.prov ++ [.leaf C.run] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.lowerField_global_i64 f l n m init st
    C hcond hforms j s1 hel hconst code ls hlow

/-- The globals-only pass registers `g_0` as an immutable `i64` global. -/
theorem firstPass_gConstI64 (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerFields { C with globalsOnly := true } (gConstI64AstAt b ls gl) { env := E } =
      .ok (gConstI64PrefixState b C E) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.firstPass b ls gl C E fr cd hcfg hforms

/-- The second pass lowers all three fields. -/
theorem secondPass_gConstI64 (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool) (L : GC.LEnv)
    (hcfg : C.cfg = configWith fr cd) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hforms : C.opts.collectForms = false) (hE : E.globals.lookup "g_0" = none) :
    lowerFields C (gConstI64AstAt b ls gl) { env := E } = .ok (gConstI64FieldsState b gl C E) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.secondPass b ls gl C E fr cd L hcfg hL
    hown hg hforms hE

/-- **Production `lowerModuleAll`** on the located module, every literal and location. -/
theorem lowerModuleAll_gConstI64AstAt (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) :
    Lower.lowerModuleAll (gConstI64AstAt b ls gl) {} =
      .ok (gConstI64Lowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.lowerModuleAll_g b ls gl

/-- **Production `lowerModule`** on the located module. -/
theorem lowerModule_gConstI64AstAt (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) :
    Lower.lowerModule (gConstI64AstAt b ls gl) =
      .ok (gConstI64Lowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.lowerModule_g b ls gl

/-- Resolve and project the lowered target, on success of the literal reader. -/
theorem resolveToCore_gConstI64Lowered (s : String) (v : Nat)
    (h : Resolve.intBits 64 s = .ok v) :
    resolveToCore (gConstI64Lowered s) = .ok (gConstI64 v.toUInt64.toBitVec) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.resolveToCore_gConstI64Lowered s v h

/-- **For every `i64` bit pattern**, the canonical spelling resolves to `gConstI64 b`. -/
theorem resolveToCore_gConstI64Lowered_intSpelling (b : BitVec 64) :
    resolveToCore (gConstI64Lowered (Literal.intSpelling b)) = .ok (gConstI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower.resolveToCore_intSpelling b

end Silmaril.Wasm.Wax.Full.Decompile.Param
