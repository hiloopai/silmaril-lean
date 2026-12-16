module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Payload.Fields
import Silmaril.Proofs.Dwarf.Info.Payload.Header
import Silmaril.Proofs.Dwarf.Info.Payload.Abbreviation
import Silmaril.Proofs.Dwarf.Info.Payload.Entries

public section
namespace Silmaril.Proofs.Dwarf.Info.Payload

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Payload
open Wire (Cursor Endian)

variable {p : Profile} {e : Endian} {sections : Sections}
variable {c rest : Cursor} {h : Header} {table : List Abbreviation}

private theorem body_sound {stack : List Nat} {es : List Event}
    (ok : Read.scan (Read.unit.step e h table) (stack, []) c = .ok (es, rest)) :
    Events e h table c es rest := by
  have aux (k : Nat) (st : List Nat × List Event) (cur : Cursor)
      (run : Read.scan.go (Read.unit.step e h table) k st cur = .ok (es, rest)) :
      ∃ tail, es = st.2.reverse ++ tail ∧ Events e h table cur tail rest := by
    induction k generalizing st cur with
    | zero => contradiction
    | succ n ih =>
      rw [Read.scan.go] at run
      obtain ⟨next, mid, step, tail⟩ := bind_iff.mp run
      unfold Read.unit.step at step
      obtain ⟨_, _, eq, step⟩ := bind_iff.mp step
      cases eq
      split at step
      · rename_i done
        have := cur.bounded.1
        cases step
        cases tail
        simp only [beq_iff_eq, Cursor.remaining] at done
        exact ⟨[], by simp, .done (by omega)⟩
      · obtain ⟨ev, stop, he, result⟩ := bind_iff.mp step
        cases result
        obtain ⟨ys, eq, bytes⟩ := ih _ _ tail
        exact ⟨ev :: ys, by simpa using eq, .cons (event_sound he) bytes⟩
  obtain ⟨ys, eq, bytes⟩ := aux (c.remaining + 1) (stack, []) c ok
  simpa [eq] using bytes

private theorem lifted {α : Type} {r : Except Error α} {a : α}
    (ok : (liftM r : Read.Parser α) c = .ok (a, rest)) : r = .ok a ∧ rest = c := by
  cases r with
  | error err => contradiction
  | ok x => cases ok; exact ⟨rfl, rfl⟩

private theorem unit_sound {fmt : Wire.Format} {id : UnitId} {u : DebugUnit}
    (ok : Read.unit p e sections fmt id c = .ok (u, rest)) :
    UnitTableBytes sections e c.data u ∧ u.header.id = id ∧
      ∃ raw first, Read.header e fmt id c = .ok (raw, first) ∧
        first.pos = u.root.pos ∧ raw.infer u.root.tag = u.header := by
  unfold Read.unit at ok
  obtain ⟨h, first, hh, tail⟩ := bind_iff.mp ok
  obtain ⟨hd, _, lim, hi⟩ := header_cursor hh
  obtain ⟨abbr, j, ha0, t1⟩ := bind_iff.mp tail
  obtain ⟨ha, hj⟩ := lifted ha0
  subst j
  have loc : Wire.resolve sections ⟨.abbrev, h.abbrevOffset⟩ = .ok abbr := by
    cases hs : Wire.resolve sections ⟨.abbrev, h.abbrevOffset⟩ <;> simp_all [Except.mapError]
  obtain ⟨data, pos, bound, _⟩ := (Wire.resolve_iff ..).mp loc
  obtain ⟨⟨table, endAbbr⟩, k, ht0, t2⟩ := bind_iff.mp t1
  obtain ⟨ht, hk⟩ := lifted ht0
  subst k
  obtain ⟨ev, mid, he, t3⟩ := bind_iff.mp t2
  cases ev with
  | close => contradiction
  | entry root =>
    let h' := h.infer root.tag
    have event : Read.event e h' table none first = .ok (.entry root, mid) := by
      unfold h' Header.infer; split <;> exact he
    have abbrEq : h'.abbrevOffset = h.abbrevOffset := by unfold h' Header.infer; split <;> rfl
    have stopEq : h'.stop = h.stop := by unfold h' Header.infer; split <;> rfl
    obtain ⟨es, last, hb, result⟩ := bind_iff.mp t3
    cases result
    have bytes := event_sound event
    have idEq : h'.id = id := by unfold h' Header.infer; split <;> exact hi
    refine ⟨?_, idEq, h, first, hh, bytes.1.symm, rfl⟩
    exact ⟨abbr, endAbbr, first, _, table, data, pos.trans abbrEq.symm, bound,
      table_sound ht, hd, bytes.1.symm, lim.trans stopEq.symm,
      .cons bytes (body_sound hb)⟩

private theorem units_sound {obj : Nat} {s : Space} {us : List DebugUnit}
    (full : c.limit = c.data.size) (ok : Read.units p e sections obj s c = .ok (us, rest)) :
    ∀ u ∈ us, UnitTableBytes sections e c.data u ∧ HeaderOrigin e c.data u := by
  have aux (k : Nat) (out : List DebugUnit) (cur : Cursor)
      (data : cur.data = c.data) (lim : cur.limit = c.data.size)
      (prior : ∀ u ∈ out, UnitTableBytes sections e c.data u ∧ HeaderOrigin e c.data u)
      (run : Read.scan.go (Read.units.step p e sections obj s) k out cur = .ok (us, rest)) :
      ∀ u ∈ us, UnitTableBytes sections e c.data u ∧ HeaderOrigin e c.data u := by
    induction k generalizing out cur with
    | zero => contradiction
    | succ n ih =>
      rw [Read.scan.go] at run
      obtain ⟨next, mid, step, tail⟩ := bind_iff.mp run
      unfold Read.units.step at step
      obtain ⟨_, _, eq, step⟩ := bind_iff.mp step
      cases eq
      split at step
      · cases step
        cases tail
        simpa only [List.mem_reverse] using prior
      · obtain ⟨_, _, eq, step⟩ := bind_iff.mp step
        cases eq
        obtain ⟨⟨fmt, body⟩, pos, hc, next⟩ := bind_iff.mp step
        obtain ⟨start, len, part⟩ := (Wire.contribution_iff ..).mp (field_iff.mp hc)
        have startData := ((Wire.length_span _ _ _ _ _ len).1.1).trans data
        have bodyData := part.1.trans startData
        have nextData := part.2.2.2.1.trans startData
        obtain ⟨⟨u, stop⟩, j, hu, result⟩ := bind_iff.mp next
        obtain ⟨hu', eq⟩ := lifted hu
        subst j
        cases result
        have nextLim := part.2.2.2.2.1.trans (((Wire.length_span _ _ _ _ _ len).1.2.1).trans lim)
        refine ih _ _ nextData nextLim ?_ tail
        intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · obtain ⟨bytes, idEq, raw, first, hh, firstEq, rawEq⟩ := unit_sound hu'
          rw [bodyData] at bytes
          refine ⟨bytes, cur, fmt, body, _, raw, first, data, ?_, lim, hc, ?_, firstEq, rawEq⟩
          · rw [idEq]
          · rwa [idEq]
        · exact prior x mem
  exact aux (c.remaining + 1) [] c rfl full (by simp) ok

theorem decode_origins {obj : Nat} {s : Space} {us : List DebugUnit}
    (ok : decode p e sections obj s = .ok us) :
    ∃ data, sections s.sectionId = some data ∧
      ∀ u ∈ us, UnitTableBytes sections e data u ∧ HeaderOrigin e data u := by
  unfold decode at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i parsed
      split at ok
      · cases ok
        exact ⟨_, by assumption, units_sound rfl parsed⟩
      · contradiction

theorem decode_tables {obj : Nat} {s : Space} {us : List DebugUnit}
    (ok : decode p e sections obj s = .ok us) :
    ∃ data, sections s.sectionId = some data ∧ ∀ u ∈ us, UnitTableBytes sections e data u := by
  obtain ⟨data, src, all⟩ := decode_origins ok
  exact ⟨data, src, fun u mem => (all u mem).1⟩

theorem decode_payloads {obj : Nat} {s : Space} {us : List DebugUnit}
    (ok : decode p e sections obj s = .ok us) :
    ∃ data, sections s.sectionId = some data ∧ ∀ u ∈ us, UnitBytes sections e data u := by
  obtain ⟨data, src, all⟩ := decode_tables ok
  refine ⟨data, src, fun u mem => ?_⟩
  obtain ⟨a, b, i, j, xs, sectionEq, pos, lim, table, tail⟩ := all u mem
  exact ⟨a, b, i, j, xs, sectionEq, pos, lim, table.1, tail⟩

end Silmaril.Proofs.Dwarf.Info.Payload
