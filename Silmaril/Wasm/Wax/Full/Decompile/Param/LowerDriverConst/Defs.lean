module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFieldCtx.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Defs

@[expose] public section

/-! # The constant template with explicit locations, and its elaboration witness (outstanding)

`constAst b` carries `Loc.dummy` everywhere. The module that `parseString (constText b)` returns
is the same module with real source locations (`SameUpToLoc`). `constAstAt b ls` is the
template with every location a parameter: the eleven slots of `ConstLocs`. Every hint is empty,
as in the parsed module. `constAstAt b ConstLocs.dummy` is `constAst b`.

`Task.constElabWitnessAt b lf lo lop li` is the one fact about elaboration that the lowering
driver still needs. The production elaboration of the body `[intLitAt b lo lop li]` in a function
at `lf` returns:
* the single typed literal `typedIntLit b …`, whose `-` (if any) is `.neg` and whose outer node
  has no hints;
* a store under which the literal's `.int` node has value type `i32`.

Only the body and the function location depend on locations: the environment `constEnv` and
the elaboration config contain none. `Task.constElabWitness b` is the instance at `Loc.dummy`,
the one `constAst b` needs.

Both are `Prop`s, not theorems: they are the elaboration lane's to prove. Every lowering step
after them is proved (`LowerDriverConst/Thms.lean`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The typing the driver hands to `lowerFuncWith` for the store `store`. -/
def constTyping (b : BitVec 32) (store : Elab.Store) : Typing :=
  ⟨store, { remap := (constFieldCtx b).info.remap,
            structFields := (constFieldCtx b).info.structFields }⟩

/-- The locations of the constant template, in source order. -/
structure ConstLocs where
  /-- The `type` field. -/
  tyField : Loc
  /-- The type definition inside it. -/
  tyEntry : Loc
  /-- The name `t_0` there. -/
  tyId : Loc
  /-- The `fn` field. -/
  fnField : Loc
  /-- The name `f_0`. -/
  fnId : Loc
  /-- The type use `t_0` of `f_0`. -/
  fnTy : Loc
  /-- The value `"run"` of the `export` attribute. -/
  attrVal : Loc
  /-- The `export` attribute. -/
  attrSpan : Loc
  /-- The body's literal (the `-` node when negative). -/
  lo : Loc
  /-- The `-` operator (unused when non-negative). -/
  lop : Loc
  /-- The literal under `-` (unused when non-negative). -/
  li : Loc

/-- Every location `Loc.dummy`, as in `constAst b`. -/
def ConstLocs.dummy : ConstLocs :=
  ⟨Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy,
    Loc.dummy, Loc.dummy, Loc.dummy⟩

/-- `Convert.intLit .i32 b` with explicit locations: the outer node at `lo`, the `-` operator
at `lop` and the literal under it at `li`; all hints empty. -/
def intLitAt (b : BitVec 32) (lo lop li : Loc) : Instr Loc :=
  if b.toInt < 0 then
    .mk (.unOp ⟨.neg, lop⟩ (.mk (.int (toString (-b.toInt).toNat)) li {})) lo {}
  else .mk (.int (toString b.toInt.toNat)) lo {}

/-- The `export = "run"` attribute with explicit locations. -/
def exportRunAt (lv lspan : Loc) : Attribute :=
  { name := "export", value := some (.mk (.string none "run".toUTF8.toList) lv {}),
    guard := none, span := lspan }

/-- The constant template `constAst b` with the locations `ls`. -/
def constAstAt (b : BitVec 32) (ls : ConstLocs) : Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType)),
      ls.tyEntry⟩], ls.tyField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
      (none, [intLitAt b ls.lo ls.lop ls.li]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩]

/-- The field-lowering context of `constAstAt b ls`: `constFieldCtx b` with the located module. -/
def constFieldCtxAt (b : BitVec 32) (ls : ConstLocs) : Lower.FieldCtx :=
  let m := constAstAt b ls
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := constEnvTypes, env0 := constEnv, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constEnv.elems.map (·.1),
        describes := constEnvTypes.filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo constEnvTypes with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse, scopeImports := constEnv.globals, run := 0 }

/-- **Outstanding.** Elaboration of the constant template's body, at any locations, yields the
typed literal. -/
def Task.constElabWitnessAt (b : BitVec 32) (lf lo lop li : Loc) : Prop :=
  ∃ (op : Located UnOp) (a ai : Annot) (h hi : Hints) (store : Elab.Store),
    Elab.run constEnv
        (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32] [intLitAt b lo lop li] lf none) =
      .ok ([typedIntLit b op a ai h hi], store) ∧
    op.desc = .neg ∧ Lower.Hints.isEmpty h = true ∧
    (constTyping b store).valType? (typedIntLeaf b a ai h hi) = some .i32

/-- **Outstanding.** The instance of `Task.constElabWitnessAt` that `constAst b` needs, stated on
`Convert.intLit` (`constElabWitness_iff`). -/
def Task.constElabWitness (b : BitVec 32) : Prop :=
  ∃ (op : Located UnOp) (a ai : Annot) (h hi : Hints) (store : Elab.Store),
    Elab.run constEnv
        (Elab.elabFuncWith (constFieldCtx b).cfg [] [.i32] [Decompile.Convert.intLit .i32 b]
          Loc.dummy none) = .ok ([typedIntLit b op a ai h hi], store) ∧
    op.desc = .neg ∧ Lower.Hints.isEmpty h = true ∧
    (constTyping b store).valType? (typedIntLeaf b a ai h hi) = some .i32

end Silmaril.Wasm.Wax.Full.Decompile.Param
