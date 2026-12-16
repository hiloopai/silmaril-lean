module

public import Silmaril.Wasm.Tools.Dwarf.Info.Checked.Defs
public import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Wasm.Tools.Dwarf

open Silmaril.Dwarf.Info

theorem Secs.checkedUnits_sound {s : Secs} {obj : Nat} {us : List DebugUnit}
    (ok : s.checkedUnits obj = .ok us) : Covers .standard obj .info s.info.size 0 us := by
  obtain ⟨bytes, eq, wf, _⟩ := decode_sound ok
  by_cases h : s.info.isEmpty <;> simp [Secs.checkedSections, Space.sectionId, h] at eq
  simpa [eq] using wf

end Silmaril.Wasm.Tools.Dwarf
