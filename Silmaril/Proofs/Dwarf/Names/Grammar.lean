module

public import Silmaril.Dwarf.Names.Index.Grammar
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Names
open Silmaril.Dwarf.Names.Index Silmaril.Dwarf.Wire

private theorem field_ok {α : Type} (r : Reader α) (c d : Cursor) (x : α) :
    (field r).run c = .ok (x, d) ↔ r c = .ok (x, d) := by
  unfold field StateT.run
  cases h : r c <;> simp [h, Except.mapError]

private theorem series_sound {α : Type} (r : Rule (Option α))
    (hr : ∀ c x d, r.parser.run c = .ok (x, d) ↔ r.encodes c x d)
    (n : Nat) (acc xs : List α) (c d : Cursor)
    (h : readSeries r.parser c acc n = .ok (xs, d)) :
    ∃ ys, Series r.encodes c ys d ∧ xs = acc.reverse ++ ys := by
  induction n generalizing c acc with
  | zero => cases h
  | succ n ih =>
    simp only [readSeries] at h
    split at h
    · cases h
    · rename_i mid he
      cases h
      exact ⟨[], .stop ((hr ..).mp he), by simp⟩
    · rename_i x mid he
      split at h
      · obtain ⟨ys, hy, hh⟩ := ih _ _ h
        exact ⟨x :: ys, .next ((hr ..).mp he) (by assumption) hy, by simpa using hh⟩
      · cases h

private theorem series_complete {α : Type} (r : Rule (Option α))
    (hr : ∀ c x d, r.parser.run c = .ok (x, d) ↔ r.encodes c x d)
    {c d : Cursor} {xs : List α} (h : Series r.encodes c xs d)
    (acc : List α) (n : Nat) (hn : c.remaining < n) :
    readSeries r.parser c acc n = .ok (acc.reverse ++ xs, d) := by
  induction h generalizing n acc with
  | stop he =>
    cases n with
    | zero => omega
    | succ n => simp [readSeries, (hr ..).mpr he]
  | @next c mid z x xs he hp _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [readSeries, (hr ..).mpr he, hp, ite_true]
      simpa using ih (x :: acc) n (by omega)

theorem parser_iff {α : Type} (r : Rule α) (c : Cursor) (x : α) (d : Cursor) :
    r.parser.run c = .ok (x, d) ↔ r.encodes c x d := by
  induction r generalizing c d with
  | ret | here => simp [Rule.parser, Rule.encodes, StateT.run, eq_comm]
  | fail => simp [Rule.parser, Rule.encodes, StateT.run]
  | fixed => exact (field_ok ..).trans (uint_iff ..)
  | unsigned => exact (field_ok ..).trans (uleb_iff ..)
  | signed => exact (field_ok ..).trans (sleb_iff ..)
  | cstring => exact (field_ok ..).trans (zbytes_iff ..)
  | slice => exact (field_ok ..).trans (take_iff ..)
  | length => exact (field_ok ..).trans (initialLength_iff ..)
  | seq r k hr hk =>
    simp only [Rule.encodes, ← hr, ← hk]
    simp only [Rule.parser, StateT.run]
    cases r.parser c with
    | error => simp
    | ok pair => cases pair; simp [and_assoc]
  | within s r hr =>
    change (r.parser.run s).map (fun p => (p, c)) = .ok (x, d) ↔ _
    simp only [Rule.encodes, ← hr]
    cases x; cases r.parser.run s <;> simp [Except.map, eq_comm]
  | series r hr =>
    constructor
    · intro h
      obtain ⟨ys, hys, he⟩ := series_sound r hr _ [] x c d h
      simpa [Rule.encodes, he] using hys
    · intro h
      exact series_complete r hr h [] _ (Nat.lt_succ_self _)

theorem framed_iff {α : Type} (e : Endian) (r : Format → Rule α)
    (c : Cursor) (x : α) (d : Cursor) :
    (framed e r).parser.run c = .ok (x, d) ↔
      ∃ f n mid body stop, LengthFields e f c n mid ∧ Partition mid body d n ∧
        (r f).encodes body x stop ∧ stop.pos = stop.limit := by
  rw [parser_iff]
  change (∃ (p : Format × Nat) (mid : Cursor), LengthFields e p.1 c p.2 mid ∧
    ∃ body outer, Partition mid body outer p.2 ∧ ∃ (q : α × Cursor) (out : Cursor),
      ((r p.1).encodes body q.1 q.2 ∧ out = outer) ∧
      (if q.2.pos = q.2.limit then Rule.ret q.1 else .fail (.malformed "trailing bytes")).encodes
        out x d) ↔ _
  constructor
  · rintro ⟨⟨f,n⟩, mid, hl, body, outer, hp, ⟨v,stop⟩, out, ⟨hr,rfl⟩, he⟩
    split at he
    · obtain ⟨rfl,rfl⟩ := he
      exact ⟨f, n, mid, body, stop, hl, hp, hr, by assumption⟩
    · cases he
  · rintro ⟨f, n, mid, body, stop, hl, hp, hr, hs⟩
    exact ⟨(f, n), mid, hl, body, d, hp, (x, stop), d, ⟨hr,rfl⟩, by simp [hs, Rule.encodes]⟩

end Silmaril.Proofs.Dwarf.Names
end
