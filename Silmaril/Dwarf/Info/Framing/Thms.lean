module

public import Silmaril.Dwarf.Info.Framing.Defs
import Silmaril.Proofs.Dwarf.Info.Framing.Path
import Silmaril.Proofs.Dwarf.Info.Framing.Bridge
import Silmaril.Proofs.Dwarf.Info.Framing.Probe
import Silmaril.Proofs.Dwarf.Info.Framing.Bytes

/-! # Checked prefixes in the original section coordinates -/

public section
namespace Silmaril.Dwarf.Info.Framing

variable {s : Session} {st last : State} {xs : List Mark} {n g : Nat}
variable {p : Profile} {e : Wire.Endian} {sec : Sections} {obj : Nat} {sp : Space}

theorem start_sound (ok : start p e sec obj sp = .ok s) :
    s.endian = e ∧ s.objectId = obj ∧ s.space = sp ∧ sec sp.sectionId = some s.data ∧
      ∃ abbr, sec .abbrev = some abbr ∧ Traversal.Run (.ofBytes abbr) s.tables :=
  Proofs.Dwarf.Info.Framing.start_sound ok

/-- Exhaustion of the record budget alone says nothing about the suffix. -/
theorem chunk_path (ok : s.chunk st n g = .ok (xs, last)) :
    Path s st xs last ∧ xs.length ≤ n ∧ (xs.length = n ∨ s.finished last ∨ g < last.pos) :=
  Proofs.Dwarf.Info.Framing.chunk_path ok

theorem prefix_path (h : Reached s st) : ∃ xs, Path s initial xs st :=
  Proofs.Dwarf.Info.Framing.prefix_path h

theorem tiling (h : Path s st xs last) : Tables.Tiling st.pos last.pos (xs.map Mark.extent) :=
  Proofs.Dwarf.Info.Framing.tiling h

/-- Splitting a record budget at any restart point preserves the marks,
the final state and errors. Both segments use the same stopping goal. -/
theorem chunk_add (s : Session) (st : State) (n k g : Nat) :
    s.chunk st (n + k) g = (s.chunk st n g).bind fun (xs, mid) =>
      (s.chunk mid k g).map fun (ys, last) => (xs ++ ys, last) :=
  Proofs.Dwarf.Info.Framing.chunk_add s st n k g

theorem scan_path (ok : s.scan = .ok (xs, last)) : Path s initial xs last ∧ s.finished last :=
  Proofs.Dwarf.Info.Framing.scan_path ok

/-- Every successful strict traversal can be framed. No second success
premise is needed, including for DWARF 4 partial units. -/
theorem strict_scan {idx : Traversal.Index} (ok : Traversal.decode p e sec obj sp = .ok idx) :
    ∃ s, start p e sec obj sp = .ok s ∧
      s.scan = .ok (idx.records.map project, ⟨s.data.size, none⟩) :=
  Proofs.Dwarf.Info.Framing.strict_scan ok

theorem lookup_map (idx : Traversal.Index) (n : Nat) :
    atStart (idx.records.map project) n = (idx.atStart n).map project :=
  Proofs.Dwarf.Info.Framing.lookup_map idx n

variable {cp next : Checkpoint s} {ans : Option Mark}

/-- Can also be applied to hand-checked finite chunk equations. -/
theorem chunk_answer (ready : Reached s st) (ok : s.chunk st n g = .ok (xs, last))
    (lo : st.pos ≤ g) (hi : g < last.pos ∨ s.finished last) :
    Answered s g (atStart xs g) :=
  Proofs.Dwarf.Info.Framing.chunk_answer ready ok lo hi

theorem advance_chunk (ok : cp.advance n g = .ok (xs, next)) :
    s.chunk cp.state n g = .ok (xs, next.state) :=
  Proofs.Dwarf.Info.Framing.advance_chunk ok

theorem probe_answer (ok : cp.probe n g = .ok (.answer ans, next)) : Answered s g ans :=
  Proofs.Dwarf.Info.Framing.probe_answer ok

/-- Positive budgets guarantee progress when a query needs another chunk. -/
theorem probe_pending (ok : cp.probe n g = .ok (.pending, next)) :
    cp.state.pos + n ≤ next.state.pos ∧ next.state.pos ≤ g ∧ s.finished next.state = false :=
  Proofs.Dwarf.Info.Framing.probe_pending ok

/-- Two checked prefixes agree even if the remaining bytes are malformed. -/
theorem answer_unique {a b : Option Mark} (x : Answered s g a) (y : Answered s g b) : a = b :=
  Proofs.Dwarf.Info.Framing.answer_unique x y

theorem answer_scan (answer : Answered s g ans) (ok : s.scan = .ok (xs, last)) :
    ans = atStart xs g :=
  Proofs.Dwarf.Info.Framing.answer_scan answer ok

/-- Restart at any certified position when the whole section is readable. -/
theorem chunk_total (ready : Reached s st) (ok : s.scan = .ok (xs, last)) (count goal : Nat) :
    ∃ marks next, s.chunk st count goal = .ok (marks, next) :=
  Proofs.Dwarf.Info.Framing.chunk_total ready ok count goal

/-- A positive or negative prefix answer agrees with strict start lookup.
This implication makes no assertion about semantic validity of opaque names. -/
theorem answer_strict {idx : Traversal.Index} (origin : start p e sec obj sp = .ok s)
    (answer : Answered s g ans) (ok : Traversal.decode p e sec obj sp = .ok idx) :
    ans = (idx.atStart g).map project :=
  Proofs.Dwarf.Info.Framing.answer_strict origin answer ok

/-- Independent header and form bytes, also for opaque vendor names. -/
theorem frames (h : Path s st xs last) : Frames s st xs last :=
  Proofs.Dwarf.Info.Framing.frames h

/-- Only the consumed prefix is certified. Pair with `start_sound` for
the complete original abbreviation section. -/
theorem answer_bytes (answer : Answered s g ans) :
    ∃ ms last, Frames s initial ms last ∧ Tables.Tiling 0 last.pos (ms.map Mark.extent) ∧
      (g < last.pos ∨ s.finished last) ∧ atStart ms g = ans := by
  obtain ⟨ms, last, path, hi, eq⟩ := answer
  exact ⟨ms, last, frames path, tiling path, hi, eq⟩

end Silmaril.Dwarf.Info.Framing
