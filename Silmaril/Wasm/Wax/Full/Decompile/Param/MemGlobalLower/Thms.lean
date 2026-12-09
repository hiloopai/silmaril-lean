module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalText.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemGlobalLower

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPrefix

/-- Either production field pass can resume on any suffix with only `out` and `prov`
advanced. This is a field-loop identity, not a replacement for module validation. -/
theorem lowerPrefix (ss : List Site) (tail : Module Loc) (st : Lower.FieldState) (C : Lower.FieldCtx) :
    Lower.lowerFieldsRec (ss.map Site.field ++ tail) st C =
      Lower.lowerFieldsRec tail (advance ss st C) C :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.lowerPrefix ss tail st C

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPrefix

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

variable (rs : List Row) (b : BitVec 32) (n : String)

/-- Renaming the symbolic memory bindings does not normalize or change any Core field. -/
theorem canonical_core : core (canonical rs) b n = core rs b n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.canonical_core rs b n

/-- Lower the located module itself, not its relocation to dummy spans. -/
theorem located (hv : ∀ r ∈ rs, r.2.Valid) (p : Module Loc)
    (hp : relocModule Loc.dummy p = ast rs b n) :
    Lower.lowerModule p = .ok (lowered (canonical rs) (some "g_0") b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.located rs b n hv p hp

/-- The production parser supplies such locations without any caller premise. -/
theorem parsed (hv : ∀ r ∈ rs, r.2.Valid) :
    ∃ p, RoundTrip.sourcePrefix (core rs b n) = .ok p ∧
      Lower.lowerModule p = .ok (lowered (canonical rs) (some "g_0") b n) := by
  obtain ⟨p, hp, he⟩ := sourcePrefix rs b n hv
  exact ⟨p, hp, located rs b n hv p he⟩

/-- Exact Core equality through decompile, render, parse, lower, resolve and project.
There is one exported immutable i32 constant global and any ordered list of plain
unexported defined memories. This is a source theorem, not an encoding claim. -/
theorem pipeline (hv : ∀ r ∈ rs, r.2.Valid) :
    RoundTrip.pipeline (core rs b n) = .ok (core rs b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.pipeline rs b n hv

/-- The validity premise is necessary as well as sufficient. -/
theorem pipeline_iff : RoundTrip.pipeline (core rs b n) = .ok (core rs b n) ↔ ∀ r ∈ rs, r.2.Valid :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.pipeline_iff rs b n

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal
