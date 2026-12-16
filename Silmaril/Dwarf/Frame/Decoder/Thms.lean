module

public import Silmaril.Dwarf.Frame.Decoder.Defs
public import Silmaril.Dwarf.Frame.Program.Thms
import Silmaril.Proofs.Dwarf.Frame.Decoder

/-! # CIE links and coverage for decoded frame descriptions -/

public section

namespace Silmaril.Dwarf.Frame

theorem Decode.entry_iff (e : Wire.Endian) (c : Wire.Cursor) (item : Decode.Entry)
    (rest : Wire.Cursor) :
    Decode.entry e c = .ok (item, rest) ↔ Decode.EntrySpan e c item rest :=
  Silmaril.Proofs.Dwarf.Frame.entry_iff e c item rest

/-- Every successful decode comes from a sequence of bounded contributions with
exact identifier bytes, starting at zero and extending to the section end. -/
theorem decodeFrame_spans (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    ∃ items, Decode.Spans e (.ofBytes bs) items ∧
      Decode.catalog e legacyWidth items = .ok s.cies ∧
      Decode.describe e s.cies items = .ok s.descriptions :=
  (Silmaril.Proofs.Dwarf.Frame.decode_spec e bs s h).2

theorem decodeFrame_linked (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) : s.Linked :=
  (Silmaril.Proofs.Dwarf.Frame.decode_spec e bs s h).1

/-- Every returned FDE has contiguous coverage over its claimed range.
Coverage among distinct FDEs is checked separately at the sampled PC. -/
theorem DebugFrame.Linked.partitions {s : DebugFrame} (h : s.Linked) {d : Description}
    (hd : d ∈ s.descriptions) :
    Partitions d.fde.cie d.fde.start d.fde.stop d.table :=
  d.fde.compile_partitions _ (h d hd).2

/-- A decoded section can use `decodeFrame_linked` to discharge the premise. -/
theorem DebugFrame.validateAt_iff (s : DebugFrame) (linked : s.Linked) (pc : Nat)
    (m : Machine) (snap : Snapshot) (eval : Evaluator) :
    s.validateAt pc m snap eval = .ok () ↔ s.CorrectAt pc m snap eval :=
  Silmaril.Proofs.Dwarf.Frame.section_at s linked pc m snap eval

end Silmaril.Dwarf.Frame
