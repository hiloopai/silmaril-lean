module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemGlobal

public section

namespace Silmaril.Wasm.Wax.Full.Resolve

/-- Inline exports count entities by kind, not by position in the field list.
This frame property needs no invariant on the incoming association list. -/
theorem count_bump_other (cs : List (Target.ExternKind × Nat))
    {k j : Target.ExternKind} (hne : k ≠ j) :
    count (bump cs k) j = count cs j :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobal.count_bump_other cs hne

end Silmaril.Wasm.Wax.Full.Resolve

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

variable (rs : List Row) (g : Option String) (b : BitVec 32) (n : String)

/-- The same name can occur in both spaces without shifting the global index. -/
theorem spaces : Resolve.spaces (lowered rs g b n).fields =
    .ok { memories := (rs.map Prod.fst).toArray, globals := #[g] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobal.spaces rs g b n

/-- Production resolution, ignoring only metadata and encoding choices. -/
theorem resolve : (Resolve.module_ {} (lowered rs g b n)).map (·.payload) = .ok (payload rs b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobal.resolve rs g b n

theorem project : Bridge.toCoreModule (payload rs b n) =
    .ok (core rs b n, Bridge.Layout.plain (core rs b n)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobal.project rs b n

/-- Exact compile-back from symbolic fields via `Resolve.module_` and `Bridge.toCoreModule`.
Neither pass validates memory limits or encodes the vector length. This is not a
validation, source lowering, or byte round-trip theorem. -/
theorem readback : resolveToCore (lowered rs g b n) = .ok (core rs b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobal.readback rs g b n

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal
