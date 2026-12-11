module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

public theorem watProfile (ms : List Wasm.MemoryType) (gs : List Cell)
    (ha : ∀ mt ∈ ms, mt.address = .i32) : NumericTypeImportsMemoriesGlobals (core ms gs) := by
  refine ⟨[], [], ms, gs.map Cell.global, by simp, by simp, ha, ?_, rfl⟩
  intro g hg
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨rfl, x.bits, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
