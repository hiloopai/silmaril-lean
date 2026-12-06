module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeTypedLower.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile.Param


/-- The production function wrapper for a shaped body and an arbitrary relocated signature. The
body-map result is the only lowering premise, so the same statement serves canonical and relocated
operator-tree fields. -/
theorem lowerFuncWith_of_treeCode_shaped
    (L : GC.LEnv) (t : Silmaril.Wasm.IntType) (e : OpTree)
    (i : Instr Loc) (s : FuncType) (_hs : TreeSignLike t s)
    (n : Ident) (_hn : n.desc = Convert.funcName 0) (typ : Option Ident)
    (attrs : List Attribute) (exports : List String)
    (store : Elab.Store) (info : TypeInfo) (_hsh : e.Shaped i)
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
        (e.tcode t) exports none) := by
  rw [Silmaril.Wasm.Wax.Full.Fragment.lowerFuncWith_eq]
  simp only [Option.map, Option.getD]
  rw [hcode]
  rw [hex, hpri]
  simp [Except.bind, Except.pure, pure, bind]

/-- The production function wrapper after the typed body has been lowered. The premise is the
typed-body map result and its unchanged lowering state. It contains no `lowerFuncWith` success
premise. -/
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
        (e.tcode t) ["run"] none) := by
  rw [Silmaril.Wasm.Wax.Full.Fragment.lowerFuncWith_eq]
  simp only [Option.map, Option.getD]
  rw [hcode]
  rw [hex, hpri]
  simp [Fragment.lowerEntry, Lower.Namespace.make, Convert.funcName, Convert.typeName,
    Convert.ident, Convert.L, Located.noLoc, Except.bind, Except.pure, pure, Option.map,
    bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeTypedLower
