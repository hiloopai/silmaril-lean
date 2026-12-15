module

public import Silmaril.Wasm.Wax.Full.Correspondence.Interfaces.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Interfaces

public section

namespace Silmaril.Wasm.Wax.Full.Correspondence

/-- No new binary inverse proof is needed once the Core section theorem is available. -/
theorem bytes_iff {p : Profile} {b a} (r : Reverse p production) :
    Decompile.Convert.decompileBytes b = .ok a ↔ ∃ c,
      Wasm.Binary.Core.Encodes b.data.toList c ∧ Wasm.Binary.Core.WithinLocalsLimit c ∧
        p.image c ∧ production c = some a :=
  Proofs.Wasm.Wax.Full.Correspondence.bytes r

/-- Current production cannot be an exact inverse for any profile
whose image contains a defined table, data, element segment or tag. -/
theorem layout_necessary {p : Profile} {c} (r : Reverse p production) (h : p.image c) :
    Decompile.Sections.Layout c :=
  Proofs.Wasm.Wax.Full.Correspondence.necessary r h

/-- Rendered representatives re-enter by both source interfaces. -/
theorem text_section {o g p read a c} (f : Forward o p) (k : KernelExact o p)
    (r : Reverse p read) (h : Printable g o p read) (e : p.emit a c) :
    ∃ d s b, read c = some d ∧ Render.render d = .ok s ∧
      frontEndString o s = .ok b ∧ frontEnd o s.toUTF8 = .ok b ∧
      p.same a b ∧ Projects o b c :=
  Proofs.Wasm.Wax.Full.Correspondence.text_section f k r h e

/-- Reverse WAT selects a grammar reading in the exact image. -/
theorem wat_iff {g o p selected aligned renamed read s a}
    (w : WatLaws g o p selected aligned renamed) (r : Reverse p read) :
    fromWat read s = some a ↔
      ∃ c, Wasm.Wat.Encodes s c ∧ selected s c ∧ p.image c ∧ read c = some a := by
  simp only [fromWat, Option.bind_eq_some_iff, w.read]
  exact ⟨fun ⟨c, ht, hd⟩ => ⟨c, ht.1, ht.2, ⟨a, r.sound hd⟩, hd⟩,
    fun ⟨c, ht, hs, _, hd⟩ => ⟨c, ⟨ht, hs⟩, hd⟩⟩

/-- Equality of trace sets is preserved and reflected in each common
environment. This does not reflect equality of instructions. -/
theorem observations_iff {p : Profile} {obs : SourceObs} (m : Meaning p obs)
    {a b c d} (h : p.emit a c) (k : p.emit b d)
    {H : Type} (P : Numerics.Profile) (host : Execution.Core.HostSemantics H)
    (s : Execution.Core.Store H) (imports : List Execution.Core.ExternAddr)
    (calls : List Binaryen.Call) :
    obs P host s imports a calls = obs P host s imports b calls ↔
      Binaryen.moduleObs P host s imports c calls = Binaryen.moduleObs P host s imports d calls := by
  have x := m h P host s imports calls
  have y := m k P host s imports calls
  exact ⟨fun e => x.symm.trans (e.trans y), fun e => x.trans (e.trans y.symm)⟩

end Silmaril.Wasm.Wax.Full.Correspondence
