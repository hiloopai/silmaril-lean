module

public import Silmaril.Dwarf.Info.Framing.Defs
import Silmaril.Dwarf.Info.Payload.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.Framing

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Framing
open Wire (Cursor)
open Traversal (Table)
variable {s : Session} {st next : State} {m : Mark} {p : Profile} {h : Header}
variable {stack : List Nat} {es : List Event} {i : Nat} {t : Table} {c mid last : Cursor}

theorem cursor_ok (hd : c.data = s.data) : s.cursor c.pos c.limit = .ok c := by
  cases c with | mk data pos limit bounded =>
  cases hd
  simp [Session.cursor, bounded]

theorem step_ok (ok : s.read st = .ok (m, next)) (lo : m.extent.start = st.pos)
    (lt : st.pos < next.pos) (hi : m.extent.stop = next.pos) (lim : next.pos ≤ s.data.size) :
    s.step st = .ok (m, next) := by
  simp [Session.step, ok, lo, lt, hi, lim]

private theorem bounds (f : Forest p h i stack es) :
    i ≤ h.stop ∧ ((stack.length == 0) = (i == h.stop)) := by
  induction f with
  | done => simp
  | close lt _ ih =>
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt ih.1)
    exact ⟨by omega, by simp [ne]⟩
  | entry fits _ _ _ =>
    obtain ⟨rfl, lt, le, _⟩ := fits
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le)
    exact ⟨by omega, by simp [ne]⟩

private theorem event_ok {a : Active} {ev : Event} (hd : c.data = s.data) (hp : c.pos = i)
    (hl : c.limit = a.header.stop)
    (evRead : Read.event s.endian a.header a.table.declarations none c = .ok (ev, mid))
    (trans : transition a ev = .ok (m, next)) (lo : m.extent.start = i) (lt : i < next.pos)
    (hi : m.extent.stop = next.pos) (lim : next.pos ≤ s.data.size) :
    s.step ⟨i, some a⟩ = .ok (m, next) := by
  have cur := cursor_ok hd
  rw [hp, hl] at cur
  apply step_ok _ lo lt hi lim
  simp [Session.read, cur, bind, Except.bind, evRead, trans]

private theorem opens (d : Die) (st : List Nat) :
    (d.opens st).length = if d.children then st.length + 1 else st.length := by
  unfold Die.opens; split <;> rfl

theorem forest (nd : (t.declarations.map Abbreviation.code).Nodup)
    (f : Forest p h i stack es) (evs : Payload.Events s.endian h t.declarations c es last)
    (hd : c.data = s.data) (hp : c.pos = i) (hl : c.limit = h.stop) :
    Path s (after h t stack.length i) (es.map (fun ev => project (.event h.id ev)))
      ⟨h.stop, none⟩ := by
  induction f generalizing c with
  | done => exact .nil _
  | @close pos stop parent parents rest lt tail ih =>
    cases evs with | cons b bs =>
    obtain ⟨d, l⟩ := Payload.event_source b
    have next := ih bs (d.trans hd) b.2.1.symm (l.trans hl)
    apply Path.cons _ next
    have le : stop ≤ s.data.size := by
      have := (bounds tail).1
      have := c.bounded.2
      rw [hd, hl] at this
      omega
    refine event_ok hd hp hl (Payload.event_read nd b) ?_ rfl lt rfl le
    simp [transition, transition.finish, Event.withParent, (bounds tail).2]
  | @entry pos parent parents rest die fits nested tail ih =>
    cases evs with | cons b bs =>
    obtain ⟨d, l⟩ := Payload.event_source b
    have next := ih bs (d.trans hd) b.2.1.symm (l.trans hl)
    apply Path.cons _ next
    obtain ⟨eq, lt, hi, _, _, tag, _⟩ := fits
    have lim := c.bounded.2
    rw [hd, hl] at lim
    refine event_ok hd hp hl (Payload.event_read nd b) ?_ eq (by dsimp [after]; omega) rfl
      (Nat.le_trans hi lim)
    simp only [transition, Event.withParent, List.length_cons, Nat.succ_ne_zero, ↓reduceIte,
      nested, tag, transition.finish]
    have done := (bounds tail).2
    rw [opens, List.length_cons] at done ⊢
    simp [done, project, Traversal.Record.extent]

theorem root {u : DebugUnit} {raw : Header} (inf : raw.infer u.root.tag = u.header)
    (nd : (t.declarations.map Abbreviation.code).Nodup) (wf : u.WellFormed p)
    (evs : Payload.Events s.endian u.header t.declarations c (.entry u.root :: u.body) last)
    (hd : c.data = s.data) (hp : c.pos = u.header.first) (hl : c.limit = u.header.stop) :
    Path s ⟨u.header.first, some ⟨raw, t, 0⟩⟩
      ((.entry u.root :: u.body).map (fun ev => project (.event u.header.id ev)))
      ⟨u.header.stop, none⟩ := by
  cases evs with | cons b bs =>
  obtain ⟨d, l⟩ := Payload.event_source b
  have next := forest nd wf.2.2 bs (d.trans hd) b.2.1.symm (l.trans hl)
  apply Path.cons _ next
  have same : raw.stop = u.header.stop := by rw [← inf]; unfold Header.infer; split <;> rfl
  have evRead := Payload.event_read (parent := none) nd b
  have readEq : Read.event s.endian u.header t.declarations none =
      Read.event s.endian raw t.declarations none := by rw [← inf]; unfold Header.infer; split <;> rfl
  rw [readEq] at evRead
  obtain ⟨eq, lt, hi, _, _, tag, _⟩ := wf.2.1
  have lim := c.bounded.2
  rw [hd, hl] at lim
  refine event_ok hd hp (hl.trans same.symm) evRead ?_ eq (by dsimp [after]; omega) rfl
    (Nat.le_trans hi lim)
  have rootTag := wf.1
  simp only [DebugUnit.headerMatches, Bool.and_eq_true] at rootTag
  have done := (bounds wf.2.2).2
  rw [opens] at done
  simp only [transition, Event.withParent, ↓reduceIte, inf, rootTag.1.2, tag, transition.finish]
  rw [opens]
  simp only [List.length_nil] at done
  simp [done, project, Traversal.Record.extent]

end Silmaril.Proofs.Dwarf.Info.Framing
