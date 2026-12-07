module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstPasses

@[expose] public section

/-! # The two field passes on the located constant-global module: theorems

For any field context `C`, starting environment `E`, literal `b` and independent locations
`ls`, `gl`, production `lowerFields` on `gConstAstAt b ls gl` from `{ env := E }`:

* `typeStep`: the type field emits `gConstTypesField` (the type field of `gConstLowered`) and
  leaves the environment unchanged.
* `firstPass`: the globals-only pass (`{ C with globalsOnly := true }`) returns
  `gConstPrefixState b C E`. It registers `g_0` as an immutable `i32` global and skips the
  function.
* `secondPass`: the second pass reaches the function field in that same state. So it is the
  function step (`GlobalConstFunc`) run from `gConstPrefixState b C E`.
* `gConstPrefix_lookup`: in that state, `g_0` is looked up as `(false, .i32)` ahead of any later
  globals, when `E` does not already bind `g_0`. This is the premise `hglob` of the function step,
  for any `C.allGlobals`, including the first pass's globals.

**Premises:** the global initializer's checked elaboration returns the typed literal, its
`.int` node is typed `i32`, and its outer hints are empty (`GlobalConstFieldAt`). Form collection
is off. `E.globals.lookup "g_0" = none` is assumed for the lookup. Module assembly
(`lowerModuleAll`'s context and environment) is not covered. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem typeStep (ls : ConstLocs) (st : FieldState) (C : FieldCtx) :
    lowerLocatedRec ⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType)),
        ls.tyEntry⟩], ls.tyField⟩ st C =
      .ok { st with out := st.out ++ [gConstTypesField], prov := st.prov ++ [.leaf C.run] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.typeStep ls st C

theorem firstPass (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (hforms : C.opts.collectForms = false)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ (intLitAt b ls.lo ls.lop ls.li)).run E).run {}
      = .ok (typedIntLit b op a ai h hi, s1))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType? ⟨s1.store, C.info⟩ (typedIntLeaf b a ai h hi) = some .i32) :
    lowerFields { C with globalsOnly := true } (gConstAstAt b ls gl) { env := E } =
      .ok (gConstPrefixState b C E) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.firstPass b ls gl C E hforms op a ai h hi
    s1 hel hop hh hT

theorem secondPass (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (hforms : C.opts.collectForms = false)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ (intLitAt b ls.lo ls.lop ls.li)).run E).run {}
      = .ok (typedIntLit b op a ai h hi, s1))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType? ⟨s1.store, C.info⟩ (typedIntLeaf b a ai h hi) = some .i32) :
    lowerFields C (gConstAstAt b ls gl) { env := E } =
      lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩
        (gConstPrefixState b C E) C :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.secondPass b ls gl C E hforms op a ai h
    hi s1 hel hop hh hT

/-- The function step's `hglob`, derived: the post-global environment of the second pass binds
`g_0` to an immutable `i32` global. -/
theorem gConstPrefix_lookup (b : BitVec 32) (C : FieldCtx) (E : ModuleEnv)
    (hE : E.globals.lookup "g_0" = none) :
    ((gConstPrefixState b C E).env.globals ++
        C.allGlobals.filter (fun (g, _, _) =>
          !((gConstPrefixState b C E).env.globals.any (·.1 == g)))).lookup "g_0" =
      some (false, .i32) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.prefix_lookup b C E hE _

end Silmaril.Wasm.Wax.Full.Decompile.Param
