module

public import Silmaril.Dwarf.Frame.Decoder.Defs
public import Silmaril.Dwarf.Frame.Program.Thms
public import Silmaril.Dwarf.Frame.Grammar.Thms
public import Silmaril.Dwarf.Frame.Expression.Thms
import Silmaril.Proofs.Dwarf.Frame.Instructions
import Silmaril.Proofs.Dwarf.Frame.Bodies
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Frame.Decoder

/-! # CIE links and coverage for decoded frame descriptions -/

public section

namespace Silmaril.Dwarf.Frame

/-- Independent byte fields for all standard primary and extended CFI opcodes. -/
theorem Decode.rawInstruction_iff (e : Wire.Endian) (w : Width) (factor : Int)
    (c : Wire.Cursor) (op : Instr) (rest : Wire.Cursor) :
    Decode.rawInstruction e w factor c = .ok (op, rest) ↔ Grammar.Encodes e w factor c op rest :=
  Silmaril.Proofs.Dwarf.Frame.raw_iff e w factor c op rest

/-- The installed reader additionally requires a permitted scalar expression. -/
theorem Decode.instruction_iff (e : Wire.Endian) (w : Width) (factor : Int)
    (c : Wire.Cursor) (op : Instr) (rest : Wire.Cursor) :
    Decode.instruction e w factor c = .ok (op, rest) ↔
      Grammar.Encodes e w factor c op rest ∧ Expression.Allowed e w op :=
  Silmaril.Proofs.Dwarf.Frame.instruction_iff e w factor c op rest

/-- The grammar covers the entire bounded stream. The reader's fuel cannot
truncate an admissible program. -/
theorem Decode.program_iff (e : Wire.Endian) (w : Width) (factor : Int) (c : Wire.Cursor)
    (ops : List Instr) : Decode.stream (Decode.instruction e w factor) c = .ok ops ↔
      Decode.ProgramBytes e w factor c ops :=
  Silmaril.Proofs.Dwarf.Frame.program_iff e w factor c ops

/-- Includes unused CIE edits and all instructions after the sampled PC. -/
theorem Decode.ProgramBytes.allowed {e : Wire.Endian} {w : Width} {f : Int}
    {c : Wire.Cursor} {ops : List Instr} (h : Decode.ProgramBytes e w f c ops) :
    ∀ op ∈ ops, Expression.Allowed e w op := by
  induction h with
  | done => simp
  | next _ ok _ ih => exact List.forall_mem_cons.mpr ⟨ok, ih⟩

theorem Decode.common_iff (e : Wire.Endian) (legacy : Option Width) (item : Decode.Entry)
    (cie : Cie) : Decode.common e legacy item = .ok cie ↔ Decode.CommonBytes e legacy item cie :=
  Silmaril.Proofs.Dwarf.Frame.common_iff e legacy item cie

theorem Decode.fields_iff (e : Wire.Endian) (item : Decode.Entry) (cie : Cie)
    (start size : Nat) (ops : List Instr) :
    Decode.fields e item cie = .ok (start, size, ops) ↔
      Decode.FrameBytes e item ⟨cie, start, size, ops⟩ :=
  Silmaril.Proofs.Dwarf.Frame.fields_iff e item cie start size ops

/-- Both CIE and FDE programs have grammar witnesses in the original section. -/
theorem decodeFrame_programOrigins (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    ∃ items, Decode.Spans e (.ofBytes bs) items ∧ s.ProgramOrigins e legacyWidth items :=
  Silmaril.Proofs.Dwarf.Frame.program_origins e bs s h

theorem Decode.entry_iff (e : Wire.Endian) (c : Wire.Cursor) (item : Decode.Entry)
    (rest : Wire.Cursor) :
    Decode.entry e c = .ok (item, rest) ↔ Decode.EntrySpan e c item rest :=
  Silmaril.Proofs.Dwarf.Frame.entry_iff e c item rest

/-- Byte-level record layout, including the initial length marker. -/
theorem Decode.entry_fields_iff (e : Wire.Endian) (c : Wire.Cursor) (item : Decode.Entry)
    (rest : Wire.Cursor) :
    Decode.entry e c = .ok (item, rest) ↔
      ∃ fmt n mid payload id,
        Wire.LengthFields e fmt c n mid ∧ Wire.Partition mid payload rest n ∧
        Wire.Field e fmt.offsetSize payload id item.body ∧ item.start = c.pos ∧
        item.ciePointer = (if id = 256 ^ fmt.offsetSize - 1 then none else some id) := by
  simp only [Decode.entry_iff, Decode.EntrySpan, Wire.initialLength_iff]

/-- A bounded body with a nonempty header precedes the rest of the input. -/
theorem Decode.EntrySpan.layout {e : Wire.Endian} {c rest : Wire.Cursor} {item : Decode.Entry}
    (h : Decode.EntrySpan e c item rest) :
    item.start = c.pos ∧ item.body.data = c.data ∧ rest.data = c.data ∧
      rest.limit = c.limit ∧ c.pos < item.body.pos ∧ item.body.limit = rest.pos :=
  Silmaril.Proofs.Dwarf.Frame.layout h

/-- No entry starts in another's body. All bodies stay in the original section. -/
theorem Decode.Spans.ordered {e : Wire.Endian} {c : Wire.Cursor} {items : List Decode.Entry}
    (h : Decode.Spans e c items) :
    (∀ i ∈ items, c.pos ≤ i.start ∧ i.body.limit ≤ c.limit ∧ i.body.data = c.data) ∧
      items.Pairwise (fun a b => a.start < b.start ∧ a.body.limit ≤ b.start) :=
  Silmaril.Proofs.Dwarf.Frame.ordered h

/-- Every successful decode comes from a sequence of bounded contributions with
exact identifier bytes, starting at zero and extending to the section end. -/
theorem decodeFrame_spans (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    ∃ items, Decode.Spans e (.ofBytes bs) items ∧
      Decode.catalog e legacyWidth items = .ok s.cies ∧
      Decode.describe e s.cies items = .ok s.descriptions :=
  (Silmaril.Proofs.Dwarf.Frame.decode_spec e bs s h).2

/-- Both passes preserve the order, multiplicity and exact section offsets
of all their entries. Each FDE retains its original CIE pointer. -/
theorem decodeFrame_inventory (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    ∃ items, Decode.Spans e (.ofBytes bs) items ∧
      s.cies.map Prod.fst = (items.filter (·.ciePointer.isNone)).map Decode.Entry.start ∧
      s.descriptions.map (fun d => (d.offset, d.cieOffset)) =
        items.filterMap (fun i => i.ciePointer.map (fun ptr => (i.start, ptr))) :=
  Silmaril.Proofs.Dwarf.Frame.decode_inventory e bs s h

/-- Each resolved link has two witnesses in the original section. The target
is the start of a CIE identified by its sentinel. -/
theorem decodeFrame_source_links (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    ∃ items, Decode.Spans e (.ofBytes bs) items ∧
      ∀ d ∈ s.descriptions, ∃ src ∈ items, ∃ target ∈ items,
        src.start = d.offset ∧ src.ciePointer = some d.cieOffset ∧
          target.start = d.cieOffset ∧ target.ciePointer = none :=
  Silmaril.Proofs.Dwarf.Frame.source_links e bs s h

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
