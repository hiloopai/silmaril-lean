module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPrefix

/-- Canonically numbered, unexported memory fields starting at index `k`. -/
def fields (ms : List Wasm.MemoryType) (k : Nat) : Module Loc :=
  (ms.zipIdx k).map fun (mt, i) => Convert.memField {} i mt

/-- The two parser spans retained by a plain memory declaration. -/
structure Site where
  key : Wasm.MemoryType × Nat
  decl : Loc
  name : Loc

def Site.field (s : Site) : Located (ModuleField Loc) :=
  let (mt, i) := s.key
  ⟨.memory ⟨Convert.memName i, s.name⟩ (MemPlain.waxAddr mt.address)
    (some (UInt64.ofNat mt.limits.min.val, mt.limits.max.map fun h => UInt64.ofNat h.val))
    none false [] [], s.decl⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPrefix
