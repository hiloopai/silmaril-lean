module

public import Silmaril.Dwarf.Info.Traversal.Defs
import Silmaril.Dwarf.Info.Payload.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.Traversal

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Traversal
open Wire (Cursor)

variable {vendor : Bool} {c : Cursor} {ts : List Table}

private theorem version {p : Profile} {pair : List Abbreviation × Cursor}
    (ok : readTableWith vendor p c = .ok pair) : ∃ v, Read.abbreviationsWith vendor p v c = .ok pair := by
  unfold readTableWith at ok
  split at ok
  · cases ok; exact ⟨.v5, by assumption⟩
  · split at ok
    · cases ok; exact ⟨.v4, by assumption⟩
    · contradiction

theorem scan_with {p : Profile} {data : ByteArray} (ok : scanWith vendor p data = .ok ts) :
    Run (.ofBytes data) ts := by
  have aux (n : Nat) (cur : Cursor) (acc : List Table) (ok : scanWith.go vendor p n cur acc = .ok ts) :
      ∃ tail, ts = acc.reverse ++ tail ∧ Run cur tail := by
    induction n generalizing cur acc with
    | zero => contradiction
    | succ n ih =>
      rw [scanWith.go] at ok
      split at ok
      · cases ok
        exact ⟨[], by simp, .done (by assumption)⟩
      · split at ok
        · contradiction
        · rename_i xs mid parsed
          split at ok
          · contradiction
          · rename_i nonempty
            obtain ⟨v, h⟩ := version parsed
            obtain ⟨tail, eq, run⟩ := ih _ _ ok
            obtain ⟨bytes, nd⟩ := Payload.table_with h
            exact ⟨_, by simpa using eq, .next bytes (by simpa using nonempty) nd run⟩
  obtain ⟨tail, rfl, h⟩ := aux (data.size + 1) (.ofBytes data) [] ok
  exact h

theorem scan_sound {p : Profile} {data : ByteArray} (ok : scan p data = .ok ts) :
    Run (.ofBytes data) ts :=
  scan_with (vendor := false) ok

theorem run_tiling (a : Run c ts) : Tables.Tiling c.pos c.limit (ts.map Table.extent) := by
  induction a with
  | done eq => rw [eq]; exact .empty _
  | next h _ _ _ ih =>
    obtain ⟨_, eq, lt⟩ := Payload.table_progress h
    rw [eq] at ih
    exact .next lt ih

theorem run_unique {other : List Table} (a : Run c ts) (b : Run c other) : ts = other := by
  induction a generalizing other with
  | done eq =>
    cases b with
    | done => rfl
    | @next _ mid _ _ h =>
      obtain ⟨_, lim, lt⟩ := Payload.table_progress h
      have := mid.bounded.1
      omega
  | @next _ mid _ _ h _ _ _ ih =>
    cases b with
    | done eq =>
      obtain ⟨_, lim, lt⟩ := Payload.table_progress h
      have := mid.bounded.1
      omega
    | next h' _ _ tail =>
      obtain ⟨rfl, rfl⟩ := Payload.table_unique h h'
      rw [ih tail]

theorem source (run : Run c ts) {t : Table} (mem : t ∈ ts) :
    (t.declarations.map Abbreviation.code).Nodup ∧
    ∃ i j, i.data = c.data ∧ i.limit = c.limit ∧ i.pos = t.extent.start ∧
      j.pos = t.extent.stop ∧ Payload.TableBytes i t.declarations j := by
  induction run with
  | done => contradiction
  | next h _ nodup _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨nodup, _, _, rfl, rfl, rfl, rfl, h⟩
    · obtain ⟨nd, i, j, d, l, rest⟩ := ih mem
      obtain ⟨data, lim, _⟩ := Payload.table_progress h
      exact ⟨nd, i, j, d.trans data, l.trans lim, rest⟩

end Silmaril.Proofs.Dwarf.Info.Traversal
