module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedLower.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedLower

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Lower

/-- Production `lowerFuncWith` for a shaped body and arbitrary relocated signature data. -/
theorem lowerFuncWith_of_treeCode_shaped
    (L : GC.LEnv) (t : Silmaril.Wasm.IntType) (e : OpTree)
    (i : Instr Loc) (s : FuncType) (hs : TreeSignLike t s)
    (n : Ident) (hn : n.desc = Convert.funcName 0) (typ : Option Ident)
    (attrs : List Attribute) (exports : List String)
    (store : Elab.Store) (info : TypeInfo) (hsh : e.Shaped i)
    (hex : Lower.exports n.desc attrs = .ok exports)
    (hpri : Lower.compilationPriority attrs = none)
    (hcode : (([e.typedAt i 3].mapM (Lower.lowerWith (Lower.lanesWith L))).run
      ⟨store, info⟩).run (Fragment.lowerEntry none s.params) =
      .ok ([e.tcode t], Fragment.lowerEntry none s.params)) :
    Lower.lowerFuncWith (Lower.lanesWith L) ⟨store, info⟩ n typ (some s)
      [e.typedAt i 3] attrs none =
      .ok (.func (some n.desc)
        (typ.map (Lower.index info.remap), some (Lower.funcType info.remap s))
        (Fragment.lowerEntry none s.params).allocated.reverse
        (e.tcode t) exports none) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedLower.lowerFuncWith_of_treeCode_shaped
    L t e i s hs n hn typ attrs exports store info hsh hex hpri hcode

/-- Production `lowerFuncWith` follows from the typed-tree body map result, using the registered
lowering lanes and preserving the empty allocation state. -/
theorem lowerFuncWith_of_treeCode (L : GC.LEnv) (t : Silmaril.Wasm.IntType) (e : OpTree)
    (store : Elab.Store) (info : TypeInfo)
    (hex : Lower.exports (Convert.ident (Convert.funcName 0)).desc
      [Convert.stringAttr "export" "run"] = .ok ["run"])
    (hpri : Lower.compilationPriority [Convert.stringAttr "export" "run"] = none)
    (hcode : (([e.typed 3].mapM (Lower.lowerWith (Lower.lanesWith L))).run
      ⟨store, info⟩).run (Fragment.lowerEntry none (treeSign t).params) =
      .ok ([e.tcode t], Fragment.lowerEntry none (treeSign t).params)) :
    Lower.lowerFuncWith (Lower.lanesWith L) ⟨store, info⟩
      (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
      (some (treeSign t)) [e.typed 3] [Convert.stringAttr "export" "run"] none =
      .ok (.func (some (Convert.ident (Convert.funcName 0)).desc)
        (some (Lower.index info.remap (Convert.ident (Convert.typeName 0))),
          some (Lower.funcType info.remap (treeSign t)))
        (Fragment.lowerEntry none (treeSign t).params).allocated.reverse
        (e.tcode t) ["run"] none) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedLower.lowerFuncWith_of_treeCode
    L t e store info hex hpri hcode

end Silmaril.Wasm.Wax.Full.Decompile.Param
