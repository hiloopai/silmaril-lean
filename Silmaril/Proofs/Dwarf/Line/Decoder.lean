module

public import Silmaril.Dwarf.Line.Defs
import Silmaril.Proofs.Dwarf.Line.Matrix
import Silmaril.Dwarf.Wire.Thms

public section

namespace Silmaril.Proofs.Dwarf.Line
open Silmaril.Dwarf Silmaril.Dwarf.Line

theorem mapError_iff {ε α : Type} (m : Except ε α) (f : ε → Error) (v : α) :
    m.mapError f = .ok v ↔ m = .ok v := by
  cases m <;> simp [Except.mapError]

theorem read_iff {α : Type} (g : Grammar α) (c rest : Wire.Cursor) (x : α) :
    g.read c = .ok (x, rest) ↔ g.Accepts c x rest := by
  induction g generalizing c rest with
  | value | reject => simp [Grammar.read, Grammar.Accepts]
  | uint => simp only [Grammar.read, Grammar.Accepts, mapError_iff, Wire.uint_iff]
  | slice => simp only [Grammar.read, Grammar.Accepts, mapError_iff, Wire.take_iff]
  | field => simp only [Grammar.read, Grammar.Accepts, mapError_iff]
  | thenRead g k ih ik =>
    simp only [Grammar.read, ok_bind, Grammar.Accepts]
    constructor
    · rintro ⟨⟨v, mid⟩, hv, hx⟩
      exact ⟨v, mid, (ih _ _ _).mp hv, (ik v _ _ _).mp hx⟩
    · rintro ⟨v, mid, hv, hx⟩
      exact ⟨(v, mid), (ih _ _ _).mpr hv, (ik v _ _ _).mpr hx⟩
  | inside body g ih =>
    simp only [Grammar.read, ok_bind, Grammar.Accepts]
    constructor
    · rintro ⟨⟨v, last⟩, hv, eq⟩
      dsimp at eq
      split at eq
      · cases Except.ok.inj eq
        exact ⟨rfl, last, (ih _ _ _).mp hv, by assumption⟩
      · contradiction
    · rintro ⟨rfl, last, hv, eq⟩
      exact ⟨(x, last), (ih _ _ _).mpr hv, by simp [eq]⟩

theorem loop_sound (e : Wire.Endian) (h : Header) (n : Nat) (c : Wire.Cursor)
    (acc out : List Op) (ok : programLoop e h n c acc = .ok out) :
    ∃ ops, Program e h c ops ∧ acc.reverse ++ ops = out := by
  induction n generalizing c acc with
  | zero =>
    simp only [programLoop] at ok
    split at ok
    · exact ⟨[], .done (by assumption), by simpa using Except.ok.inj ok⟩
    · contradiction
  | succ n ih =>
    simp only [programLoop] at ok
    split at ok
    · exact ⟨[], .done (by assumption), by simpa using Except.ok.inj ok⟩
    · obtain ⟨⟨op, mid⟩, ho, tail⟩ := (ok_bind _ _ _).mp ok
      dsimp at tail
      split at tail
      · obtain ⟨ops, ht, he⟩ := ih _ _ tail
        refine ⟨op :: ops, .more ((read_iff _ _ _ _).mp ho) (by assumption) ht, ?_⟩
        simpa [List.append_assoc] using he
      · contradiction

theorem loop_complete (e : Wire.Endian) (h : Header) (c : Wire.Cursor) (ops : List Op)
    (spec : Program e h c ops) (n : Nat) (enough : c.remaining ≤ n) (acc : List Op) :
    programLoop e h n c acc = .ok (acc.reverse ++ ops) := by
  induction spec generalizing acc n with
  | done hd => cases n <;> simp [programLoop, hd]
  | @more c mid op ops head progress _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : c.remaining ≠ 0 := by omega
      rw [programLoop, ite_eq_right hn, ok_bind]
      refine ⟨(op, mid), (read_iff _ _ _ _).mpr head, ?_⟩
      simpa [progress, List.append_assoc] using ih n (by omega) (op :: acc)

theorem program_iff (e : Wire.Endian) (h : Header) (c : Wire.Cursor) (ops : List Op) :
    program e h c = .ok ops ↔ Program e h c ops := by
  constructor
  · intro ok
    obtain ⟨xs, hx, rfl⟩ := loop_sound e h _ c [] ops ok
    exact hx
  · intro hp
    exact loop_complete e h c ops hp _ (Nat.le_refl _) []

theorem decode_iff (ctx : Context) (c rest : Wire.Cursor) (t : Table) :
    decode ctx c = .ok (t, rest) ↔ Encodes ctx c t rest := by
  simp only [decode, ok_bind, mapError_iff, Encodes]
  constructor
  · rintro ⟨⟨⟨fmt, body⟩, tail⟩, bounds, ⟨h, start⟩, hh, ops, prog, m, exec, eq⟩
    cases Except.ok.inj eq
    exact ⟨body, start, bounds, (read_iff _ _ _ _).mp hh,
      (program_iff _ _ _ _).mp prog, (run_iff _ _ _).mp exec⟩
  · rintro ⟨body, start, bounds, hh, prog, exec⟩
    exact ⟨((t.format, body), rest), bounds, (t.header, start), (read_iff _ _ _ _).mpr hh,
      t.ops, (program_iff _ _ _ _).mpr prog, t.matrix, (run_iff _ _ _).mpr exec, rfl⟩

theorem decodeAt_iff (ctx : Context) (off : Nat) (t : Table) :
    decodeAt ctx off = .ok t ↔
      ∃ c rest, ctx.sections .line = some c.data ∧ c.pos = off ∧ c.limit = c.data.size ∧
        off < c.data.size ∧ Encodes ctx c t rest := by
  simp only [decodeAt, ok_bind, mapError_iff, Wire.resolve_iff]
  constructor
  · rintro ⟨c, ⟨hs, pos, limit, lt⟩, ⟨table, rest⟩, ok, eq⟩
    cases Except.ok.inj eq
    exact ⟨c, rest, hs, pos, limit, by omega, (decode_iff _ _ _ _).mp ok⟩
  · rintro ⟨c, rest, hs, pos, limit, lt, ok⟩
    exact ⟨c, ⟨hs, pos, limit, by omega⟩, (t, rest), (decode_iff _ _ _ _).mpr ok, rfl⟩

end Silmaril.Proofs.Dwarf.Line
