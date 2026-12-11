module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalText.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPrefix

/-- Decompilation numbers memories independently of the original symbolic names. -/
def named (key : Wasm.MemoryType × Nat) : MemGlobal.Row :=
  (some (Convert.memName key.2), key.1)

def Site.out (s : Site) : Target.Text.ModuleField := MemGlobal.memory (named s.key)

/-- Plain memory declarations emit fields and provenance; the environment was
already populated by collection. All other state, including defined globals, is preserved. -/
def advance (ss : List Site) (st : Lower.FieldState) (C : Lower.FieldCtx) : Lower.FieldState :=
  { st with out := st.out ++ ss.map Site.out, prov := st.prov ++ ss.map fun _ => .leaf C.run }

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPrefix

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

def canonical (rs : List Row) : List Row := (rs.map Prod.snd).zipIdx.map MemPrefix.named

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal
