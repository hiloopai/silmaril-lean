module

public import Silmaril.Dwarf.Types.Entries.Layout.Defs
public import Silmaril.Dwarf.Types.Thms
import Silmaril.Proofs.Dwarf.Types.Entries.Layout.Alignment
import Silmaril.Proofs.Dwarf.Types.Entries.Layout.Check

/-! # Alignment evidence and static layout correspondence -/

public section
namespace Silmaril.Dwarf.Types.Entries.Layout

/-- Inference requires absence. A declaration is exactly a positive DWARF 5 constant. -/
theorem alignment?_iff (d : Info.Target) (fallback : Nat) (a : Alignment) :
    alignment? d fallback = some a ↔ a.Reports d fallback :=
  Proofs.Dwarf.Types.Entries.Layout.reports d fallback a

/-- Every aligned instance places the subobject at an address satisfying both requirements. -/
theorem Compatible.address {parent offset required natural addr : Nat}
    (h : Compatible parent offset required natural) (ha : parent ∣ addr) :
    required ∣ addr + offset ∧ natural ∣ addr + offset := by
  have hd := Nat.dvd_add (Nat.dvd_trans h.2.2.1 ha) h.2.2.2.1
  exact ⟨hd, Nat.dvd_trans h.2.2.2.2 hd⟩

variable {c : Context} {t : Table} {src : Info.UnitId} {ref : Info.Reference}
  {key : Nat → Nat} {ir : Compiler} {expected root i : Nat} {n : Node}

/-- Extraction establishes unit structure, dependency validity and all storage predicates. -/
theorem extract_sound (h : extract c = .ok t) : t.Complies c :=
  Proofs.Dwarf.Types.Entries.Layout.extraction h

/-- Comparison is exact for independent graph and alignment agreement. -/
theorem Table.compare_iff :
    t.compare root key ir expected = .ok () ↔ t.Correct root key ir expected :=
  Proofs.Dwarf.Types.Entries.Layout.comparison

/-- Success requires a bound root, successful extraction and both compiler checks. -/
theorem verify_iff :
    verify c src ref key ir expected = .ok (root, t) ↔
      c.link? src ref = some root ∧ extract c = .ok t ∧ t.Correct root key ir expected :=
  Proofs.Dwarf.Types.Entries.Layout.verification

/-- Every node has a describing DIE and both independent compiler observations. -/
theorem Table.Complies.node (h : t.Complies c) (hc : t.Correct root key ir expected)
    (hn : t.nodes[i]? = some n) :
    ir.shapes (key i) = some (n.shape.rename key) ∧
    ir.requirements (key i) = some (n.alignment.bytes, n.slots.map Slot.requirement) ∧
    ∃ d, c.targets[i]? = some d ∧ n.Describes c t d :=
  Proofs.Dwarf.Types.Entries.Layout.node h hc hn

/-- At each ordinal, the storage graph and the extended layout describe the same child. -/
theorem Node.Describes.slot {d : Info.Target} {k : RecordKind} {b j : Nat} {ms : List Member}
    {f : Slot}
    (hn : n.Describes c t d) (hs : n.shape = .record k b ms) (hf : n.slots[j]? = some f) :
    ms[j]? = some f.member ∧ ∃ x, (children d)[j]? = some x ∧
      f.Describes c t x k b n.alignment.bytes :=
  Proofs.Dwarf.Types.Entries.Layout.slot hn hs hf

/-- A non-bit slot meets its effective and compiler type requirements at every
aligned parent address by `Compatible.address`. -/
theorem Slot.Describes.requirements {f : Slot} {d : Info.Target} {k : RecordKind} {b p : Nat}
    (h : f.Describes c t d k b p) (hc : t.Matches key ir) (hw : f.member.bitField = false) :
    ∃ a natural rs, f.alignment = some a ∧ a.Reports d natural ∧
      ir.requirements (key f.member.typeId) = some (natural, rs) ∧
      Compatible p (f.member.start / 8) a.bytes natural :=
  Proofs.Dwarf.Types.Entries.Layout.requirements h hc hw

/-- One ordinal identifies the original DIE, the compiler bit range (including its
renamed type ID), and the exact role, access and alignment obligation. -/
theorem Table.Complies.correspondence {k : RecordKind} {b j : Nat}
    {ms : List Member} {f : Slot}
    (h : t.Complies c) (hc : t.Correct root key ir expected) (hn : t.nodes[i]? = some n)
    (hs : n.shape = .record k b ms) (hf : n.slots[j]? = some f) :
    ∃ d x s rs, c.targets[i]? = some d ∧ (children d)[j]? = some x ∧
      f.Describes c t x k b n.alignment.bytes ∧
      ir.shapes (key i) = some s ∧ s.select? (.field j) = some (f.member.span.rename key) ∧
      ir.requirements (key i) = some (n.alignment.bytes, rs) ∧ rs[j]? = some f.requirement :=
  Proofs.Dwarf.Types.Entries.Layout.correspondence h hc hn hs hf

end Silmaril.Dwarf.Types.Entries.Layout
