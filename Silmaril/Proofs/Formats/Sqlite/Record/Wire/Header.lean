module

public import Silmaril.Formats.Sqlite.Record.Wire.Defs
import Silmaril.Formats.Sqlite.Record.Layout.Thms
import Silmaril.Formats.Sqlite.Record.Admission.Thms
import Silmaril.Formats.Sqlite.Varint.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Record.Wire

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Record

variable {a b : File.View} {stop : Nat}

private theorem read_prefix (same : ∀ i < stop, b.get? i = a.get? i)
    {fuel off acc v n : Nat} (h : Varint.readAux? a fuel off acc = some (v, n)) (hn : n ≤ stop) :
    Varint.readAux? b fuel off acc = some (v, n) := by
  induction fuel generalizing off acc with
  | zero => cases h
  | succ k ih =>
    have eq := same off (Nat.lt_of_lt_of_le (Varint.readAux?_progress _ _ _ _ _ _ h).1 hn)
    cases k with
    | zero => simpa only [Varint.readAux?, eq] using h
    | succ k =>
      simp only [Varint.readAux?, eq] at h ⊢
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨x, hx, ?_⟩
      split <;> simp_all

private theorem codes_prefix (same : ∀ i < stop, b.get? i = a.get? i)
    {fuel off : Nat} {xs : List Nat} (h : headerAux? a stop fuel off = some xs) :
    headerAux? b stop fuel off = some xs := by
  induction fuel generalizing off xs with
  | zero => exact h
  | succ k ih =>
    simp only [headerAux?] at h ⊢
    split at h
    · simp_all
    · rename_i ne
      split at h
      · cases h
      · rename_i inside
        obtain ⟨⟨code, next⟩, hv, rest⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at rest
        split at rest
        · cases rest
        · rename_i bound
          have rd : Varint.readNat? b off = some (code, next) := read_prefix same hv (by omega)
          obtain ⟨tail, ht, hs⟩ := Option.bind_eq_some_iff.mp rest
          simpa [ne, inside, rd, bound, ih ht] using hs

private theorem extract_prefix {data : ByteArray} (within : stop ≤ data.size) (i : Nat) (hi : i < stop) :
    (File.View.ofByteArray (data.extract 0 stop)).get? i = (File.View.ofByteArray data).get? i := by
  have hi' := Nat.lt_of_lt_of_le hi within
  simp [File.View.ofByteArray, File.View.ofBytes, File.View.get?, Silmaril.Formats.Bytes.length,
    hi, hi', ByteArray.getElem_extract]

theorem header_read {data : ByteArray} {r : Parsed} (parsed : Wire.record? data = some r) :
    Wire.header? (data.extract 0 r.headerSize) = some (r.columns.toList.map Column.code) := by
  unfold Wire.record? parse? at parsed
  obtain ⟨⟨size, first⟩, rd, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  dsimp only at parsed
  split at parsed
  · cases parsed
  · rename_i inside
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at inside
    obtain ⟨codes, hc, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨⟨cols, next⟩, hcols, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    dsimp only at parsed
    split at parsed
    · cases parsed
    · cases parsed
      have order := (columnsAux?_layout _ _ _ inside.2 hcols).1
      have valid := ((columnsAux?_admission _ _ _ inside.2).mp ⟨_, _, hcols⟩).1
      have all : codes.all Wire.persistent := List.all_eq_true.mpr fun code mem => by
        unfold Wire.persistent
        split
        · rename_i tag e
          exact (valid code mem tag e).elim
        · rfl
      have hsize : size ≤ data.size := inside.2
      have same := extract_prefix hsize
      have hr : Varint.readNat? (.ofByteArray (data.extract 0 size)) 0 = some (size, first) :=
        read_prefix same rd inside.1
      have hc' := codes_prefix same hc
      simp [-List.all_eq_true, guard, Wire.header?, hr, hc', hsize, inside.1, all, order]

end Silmaril.Proofs.Formats.Sqlite.Record.Wire
