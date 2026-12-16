module

public import Silmaril.Formats.Feather.Lattice.Lossless.Dictionary.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Dictionary.Agreement

/-! Uncompressed little-endian V5 singleton Utf8 dictionary files.
[IPC files](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1557-L1569)
apply deltas in footer order. All completed records use the final dictionary.
The [index bitmap](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1058-L1072)
counts null indices independently of null dictionary entries. A null index
and a live index into a null entry have different native indices but yield
the same logical null. Present empty and multibyte strings stay exact. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Dictionary

open Silmaril.Relational
open Arrow.Dictionary (Field)
open Arrow.Dictionary.File (BatchError)
open Arrow.Dictionary.Stream (Batch DictionaryValues referenceExpand)
open V2.Dictionary
open Updates (Entry)

variable {limits : Arrow.Dictionary.File.Delta.Limits} {input : KBytes}
  {f : Field} {hs : List Entry} {dict : DictionaryValues} {bs : List Batch} {stop : Option BatchError}

/-- Independent original bytes determine the exact typed trace, even on a body refusal. -/
theorem events_eq (w : Source limits input f hs dict bs stop) :
    events limits input = .ok ⟨schema f, trace f bs stop⟩ :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.events_eq w

/-- An opening error publishes neither a schema nor any completed rows. -/
theorem opening_iff (e : Arrow.Dictionary.File.Delta.OpenError) :
    events limits input = .error (.opening e) ↔ Arrow.Dictionary.File.Delta.readIndex limits input = .error e :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.opening_iff e

/-- Record-header refusal precedes dictionary and record-body decoding. -/
theorem header_error {foot : Arrow.Dictionary.DeltaFileFooter} {base : Entry} {adds : List Entry}
    {budget : Arrow.Dictionary.File.Delta.Internal.Budget} {e : Arrow.Dictionary.File.OpenError}
    (w : Framing.FileAt limits input foot)
    (updates : Updates.Replay limits.file.ipc input foot.field false 0 (Updates.initial limits)
      (foot.base :: foot.deltas) (.ok (base :: adds, budget)))
    (bad : Records.Replay limits.file.ipc input foot.field 0 limits.file.totalRows foot.records (.error e)) :
    events limits input = .error (.opening (.file e)) :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.header_error w updates bad

/-- A read error retains the failing ordinal, original frame offset and native cause. -/
theorem failed {e : BatchError} (w : Source limits input f hs dict bs (some e)) :
    (trace f bs (some e)).termination = .readError (.reading bs.length e) ∧
      ∃ h, hs[bs.length]? = some h ∧ e.offset = h.1.offset :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.failed w

/-- Each collected row contains exactly the selected optional string. -/
theorem flattened (f : Field) (bs : List Batch) (stop : Option BatchError) :
    (trace f bs stop).rows = (flat bs).map (row f) :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.flattened f bs stop

/-- Preserve every completed cut, including zero. Only EOS certifies all records were consumed. -/
theorem shape (w : Source limits input f hs dict bs stop) :
    let t := trace f bs stop
    let cuts := (Records.cuts hs).take bs.length
    t.batches.map (·.rowCount) = cuts ∧ t.collect.table.rowCount = cuts.sum ∧
      (t.termination = .eos ↔ bs.length = hs.length) ∧
      ∀ b ∈ bs, referenceExpand dict b.indices = some b.values :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.shape w

/-- Collection compares the entire normalized field, ordered decoded values and
terminal outcome. It forgets individual cuts, physical indices and dictionary
storage. A read error still carries the ordinal, including prior empty batches. -/
theorem agreement {lim : Arrow.Dictionary.File.Delta.Limits} {data : KBytes}
    {g : Field} {ks : List Entry} {other : DictionaryValues} {cs : List Batch} {endAt : Option BatchError}
    (w : Source limits input f hs dict bs stop) (v : Source lim data g ks other cs endAt) :
    Arrow.Events.EventStream.Equivalent (events limits input) (events lim data) ↔
      f = g ∧ flat bs = flat cs ∧ terminal bs.length stop = terminal cs.length endAt :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.agreement w v

/-- Checked keep-all projections allow repetition and zero columns. They retain
all completed cuts, height and termination without relaxing any source checks. -/
theorem projected (w : Source limits input f hs dict bs stop) (p : Scan.Projection (schema f)) :
    let t := (trace f bs stop).scan p (fun _ => some true)
    let cuts := (Records.cuts hs).take bs.length
    t.rows = p.project ((flat bs).map (row f)) ∧ t.batches.map (·.rowCount) = cuts ∧
      t.collect.table.rowCount = cuts.sum ∧ t.termination = terminal bs.length stop :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.projected w p

/-- Requiredness excludes absent indices. Decoded non-nullness additionally
requires exactly the referenced entries to be present. -/
theorem required_iff (w : Source limits input f hs dict bs stop) (required : f.nullable = false)
    {b : Batch} (mem : b ∈ bs) :
    none ∉ b.indices ∧ (none ∉ b.values ↔ Referenced dict b.indices) :=
  Proofs.Formats.Feather.Lattice.Lossless.Dictionary.required_iff w required mem

end Silmaril.Formats.Feather.Lattice.Lossless.Dictionary
