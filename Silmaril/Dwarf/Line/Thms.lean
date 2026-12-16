module

public import Silmaril.Dwarf.Line.Defs
public import Silmaril.Dwarf.Line.Attribution.Thms
import Silmaril.Proofs.Dwarf.Line.Matrix
import Silmaril.Proofs.Dwarf.Line.Order
import Silmaril.Proofs.Dwarf.Line.Paths
import Silmaril.Proofs.Dwarf.Line.Files
import Silmaril.Proofs.Dwarf.Line.Unit
import Silmaril.Proofs.Dwarf.Line.Identity
import Silmaril.Proofs.Dwarf.Line.Decoder

/-! # DWARF line program refinement, range semantics and source validation -/

public section

namespace Silmaril.Dwarf.Line

/-- Multi-operation advance always selects a real slot. -/
theorem PC.advance_slot (p : PC) (h : Header) (n : Nat) (pos : 0 < h.maxOps) :
    (p.advance h n).opIndex < h.maxOps :=
  Nat.mod_lt _ pos

theorem PC.advance_scalar (p : PC) (h : Header) (n : Nat)
    (one : h.maxOps = 1) (zero : p.opIndex = 0) :
    p.advance h n = ⟨p.address + h.minLength * n, 0⟩ := by
  simp [advance, one, zero, Nat.mod_one]

/-- The evaluator implements the relational execution, including end-of-input checks. -/
theorem run_iff (h : Header) (ops : List Op) (m : Matrix) :
    run h ops = .ok m ↔ Produces h ops m :=
  Proofs.Dwarf.Line.run_iff h ops m

/-- Every interval is nondecreasing. This imposes no order between sequences. -/
theorem produces_ordered {h : Header} {ops : List Op} {m : Matrix} {span : Span}
    (hp : Produces h ops m) (hc : Consecutive m.entries span) :
    ¬ span.limit.before span.row.regs.pc :=
  Proofs.Dwarf.Line.produces_ordered hp hc

/-- Nonempty matrices end with a marker. The last row never extends to infinity. -/
theorem produces_closed {h : Header} {ops : List Op} {m : Matrix}
    (hp : Produces h ops m) : m.entries = [] ∨ ∃ a, m.entries.getLast? = some (.stop a) :=
  Proofs.Dwarf.Line.produces_closed hp

theorem mem_spans (es : List Entry) (s : Span) :
    s ∈ spans es ↔ Consecutive es s :=
  Proofs.Dwarf.Line.mem_spans es s

/-- Exact membership for all overlaps. A marker cannot contribute a source row. -/
theorem mem_lookup (es : List Entry) (p : PC) (s : Span) :
    s ∈ lookup es p ↔ Consecutive es s ∧ s.covers p := by
  simp only [lookup, List.mem_filter, decide_eq_true_eq, mem_spans]

theorem Span.excludes_limit (s : Span) : ¬ s.covers s.limit := by
  simp [covers, PC.before]

theorem Span.coincident (s : Span) (p : PC) (eq : s.limit = s.row.regs.pc) :
    ¬ s.covers p := by
  simp [covers, eq]

theorem mem_events (es : List Entry) (p : PC) (r : Row) :
    r ∈ events es p ↔ .row r ∈ es ∧ r.regs.pc = p :=
  Proofs.Dwarf.Line.mem_events es p r

/-- Exact source agreement on the enumerated domain. -/
theorem validate_iff (es : List Entry) (pcs : List PC) (expected : PC → List (Option Source)) :
    validate es pcs expected = true ↔ CorrectOn es (· ∈ pcs) (fun p x => x ∈ expected p) :=
  Proofs.Dwarf.Line.validate_iff es pcs expected

/-- Bridge finite evidence to an arbitrary compiler relation. The client
proves that the enumeration covers every operation of interest. -/
theorem correctOn_of_validate {es : List Entry} {pcs : List PC}
    {expected : PC → List (Option Source)} {domain : PC → Prop}
    {origin : PC → Option Source → Prop} (checked : validate es pcs expected = true)
    (cover : ∀ p, domain p → p ∈ pcs)
    (reference : ∀ p, domain p → ∀ src, src ∈ expected p ↔ origin p src) :
    CorrectOn es domain origin := by
  intro p hp src
  exact ((validate_iff _ _ _).mp checked p (cover p hp) src).trans (reference p hp src)

theorem validateEvents_iff (es : List Entry) (pcs : List PC) (expected : PC → List Row) :
    validateEvents es pcs expected = true ↔ ∀ p ∈ pcs, events es p = expected p := by
  simp only [validateEvents, List.all_eq_true, decide_eq_true_eq]

/-- Inline and referenced paths stop at the first NUL of their own slice. -/
theorem Fields.path_iff (c rest : Wire.Cursor) (xs : Path) :
    path c = .ok (xs, rest) ↔ PathField c xs rest :=
  Proofs.Dwarf.Line.path_iff c rest xs

/-- The selected string entry and its terminated bytes belong to the DWO. -/
theorem splitString_sound {e : Wire.Endian} {sections : Info.Sections} {fmt : Wire.Format}
    {i : Nat} {name : Path} (ok : splitString e sections fmt i = .ok name) :
    SplitString e sections fmt i name :=
  Proofs.Dwarf.Line.splitString_sound ok

theorem anchor_iff (base part full : Path) :
    anchor base part = full ↔ Anchored base part full :=
  Proofs.Dwarf.Line.anchor_iff base part full

theorem FileKey.resolvePosix_iff (key : FileKey) (imageDir full : Path) :
    key.resolvePosix imageDir = some full ↔ key.Names imageDir full :=
  Proofs.Dwarf.Line.resolvePosix_iff key imageDir full

theorem FileKey.Names.unique {k : FileKey} {base a b : Path}
    (ha : k.Names base a) (hb : k.Names base b) : a = b :=
  Option.some.inj (((k.resolvePosix_iff base a).mpr ha).symm.trans ((k.resolvePosix_iff base b).mpr hb))

theorem Grammar.read_iff {α : Type} (g : Grammar α) (c rest : Wire.Cursor) (x : α) :
    g.read c = .ok (x, rest) ↔ g.Accepts c x rest :=
  Proofs.Dwarf.Line.read_iff g c rest x

theorem program_iff (e : Wire.Endian) (h : Header) (c : Wire.Cursor) (ops : List Op) :
    program e h c = .ok ops ↔ Program e h c ops :=
  Proofs.Dwarf.Line.program_iff e h c ops

/-- Soundness and completeness for the grammar, instruction stream, matrix and suffix. -/
theorem decode_iff (ctx : Context) (c rest : Wire.Cursor) (t : Table) :
    decode ctx c = .ok (t, rest) ↔ Encodes ctx c t rest :=
  Proofs.Dwarf.Line.decode_iff ctx c rest t

theorem decodeAt_iff (ctx : Context) (off : Nat) (t : Table) :
    decodeAt ctx off = .ok t ↔
      ∃ c rest, ctx.sections .line = some c.data ∧ c.pos = off ∧ c.limit = c.data.size ∧
        off < c.data.size ∧ Encodes ctx c t rest :=
  Proofs.Dwarf.Line.decodeAt_iff ctx off t

/-- End-to-end contract for a consumer checking an independent finite source map. -/
theorem checked_iff (ctx : Context) (c rest : Wire.Cursor) (t : Table)
    (pcs : List PC) (expected : PC → List (Option Source)) :
    (decode ctx c = .ok (t, rest) ∧ t.validate pcs expected = true) ↔
      Encodes ctx c t rest ∧ (∀ p ∈ pcs, t.header.acceptsPC p = true) ∧
      CorrectOn t.matrix.entries (· ∈ pcs) (fun p x => x ∈ expected p) := by
  simp only [decode_iff, Table.validate, Bool.and_eq_true, List.all_eq_true, validate_iff]

/-- Selection uses the complete info and line sections of one ordinary object. -/
theorem openUnit_sound {image : Image} {start : Nat} {ut : UnitTable}
    (ok : openUnit image start = .ok ut) : Linked image start ut :=
  Proofs.Dwarf.Line.openUnit_sound ok

variable {image : Image} {start : Nat} {history : History} {ut : UnitTable} {obs : Inputs}

/-- Independent source identity for an already materialized table. -/
theorem checkInputs_sound (evidence : Witnessed history image (image.id start) obs)
    (ok : checkInputs ut obs = true) : Identified history image start ut obs.invocation :=
  Proofs.Dwarf.Line.checkInputs_sound evidence ok

/-- Byte-to-source contract. The history supplies compiler evidence for the same object and CU. -/
theorem checkUnit_sound (evidence : Witnessed history image (image.id start) obs)
    (ok : checkUnit image start obs = .ok ut) :
    Linked image start ut ∧ Identified history image start ut obs.invocation :=
  Proofs.Dwarf.Line.checkUnit_sound evidence ok

/-- Every emitted row identifies exactly one compiler source ID and input snapshot. -/
theorem row_identity {inv : Invocation} {r : Row}
    (h : Identified history image start ut inv) (mem : .row r ∈ ut.table.matrix.entries) :
    ∃ id src, history.assigned r.regs.file id ∧ history.opened id src ∧
      r.key.Names inv.imageDir src.path ∧
      ∀ j other, history.assigned r.regs.file j → history.opened j other → j = id ∧ other = src :=
  Proofs.Dwarf.Line.row_identity h mem

end Silmaril.Dwarf.Line
