module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs

@[expose] public section

/-! # One plain memory field: the located source, the lowered text and the Core memory

The terms the lowering side of the plain-memory round trip is stated with:
* `memAstAt x a lo hi l0 l1`: the one-field module `memory x: a [lo(, hi)];` with the field at
  `l0` and the name at `l1`. Every module equal to `[memTarget x a lo hi]` up to locations has
  this form (`MemPlainLower.memAstAt_of_reloc`);
* `memLowered x a lo hi`: the text module production lowering returns for it;
* `memCore a lo hi`: the Core memory type the Core projection returns for it. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm.Wax.Full

/-- The plain memory module at field location `l0` and name location `l1`. -/
def memAstAt (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) (l0 l1 : Loc) :
    Module Loc :=
  [⟨.memory ⟨x, l1⟩ a (some (lo, hi)) none false [] [], l0⟩]

/-- The lowered memory field: named `x`, no import, no export. -/
def memOut (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    Target.Text.ModuleField :=
  .memory (some x) (Lower.limitsOf a (some (lo, hi)) none false) none []

/-- The lowered module: that field alone. -/
def memLowered (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    Target.Text.Module :=
  { fields := [memOut x a lo hi] }

/-- The Core memory type with address type `a` and limits `lo`, `hi`. -/
def memCore (a : AddrType) (lo : UInt64) (hi : Option UInt64) : Silmaril.Wasm.MemoryType :=
  ⟨Bridge.toCoreAddr (Lower.addrType a), ⟨lo.toFin, hi.map UInt64.toFin⟩⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
