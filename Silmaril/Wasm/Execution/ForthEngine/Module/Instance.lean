module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs

/-! # Bindings of a resident interpreter at the current Core store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module

open Core

def initialMemory (maxPages : Option Nat) : MemInst :=
  ⟨memory maxPages, ByteArray.mk (Array.replicate 65536 0)⟩

/-- `n` counts imported words. `base` is the first fresh function address
at allocation, which need not equal `n`. The store can change on every call.
Memory contents, provider behavior and table contents are separate invariants. -/
structure Installed {H : Type} (s : Store H) (mi : ModuleInst) (n base : Nat) (b : Bodies) : Prop where
  lookup (e : Export) : Game.Accept.exportFunc? mi e.name = some (base + e.ordinal)
  index (e : Export) : mi.funcs[(e.idx n).toNat]? = some (base + e.ordinal)
  typeAt (e : Export) : mi.types[(e.typeIdx n).toNat]? = some e.defined
  atFunc (e : Export) :
    s.funcs[base + e.ordinal]? = some ⟨e.defined, mi, .wasm (e.func n b)⟩

/-- Observable bindings at allocation. Also holds after dropping a declarative
segment. The type and code of every extension function are included. -/
structure Allocated {H : Type} (s t : Store H) (mi : ModuleInst) (as : List Nat)
    (ws : Words.Table) (b : Bodies) (x : Extra) : Prop where
  installed : Installed t mi ws.length s.funcs.length b
  prefixFuncs : s.funcs <+: t.funcs
  functions : mi.funcs = as ++ (List.range (10 + x.funcs.length)).map (s.funcs.length + ·)
  types : mi.types = allocTypes (assemble ws b x).types
  memories : mi.mems = [s.mems.length]
  mems : t.mems = s.mems ++ [initialMemory x.maxPages]
  exports : (assemble ws b x).exports.mapM (allocExport? mi) = some mi.exports
  localAt {i : Nat} {fn : Func} {dt : Validation.DefType}
    (hf : (assemble ws b x).funcs[i]? = some fn) (ht : mi.types[fn.type.toNat]? = some dt) :
    t.funcs[s.funcs.length + i]? = some ⟨dt, mi, .wasm fn⟩

end Silmaril.Wasm.Execution.ForthEngine.Module
