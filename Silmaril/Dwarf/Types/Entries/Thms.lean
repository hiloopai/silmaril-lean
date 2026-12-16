module

public import Silmaril.Dwarf.Types.Entries.Defs
public import Silmaril.Dwarf.Types.Thms
public import Silmaril.Dwarf.Types.Entries.Layout.Thms
public import Silmaril.Dwarf.Types.Entries.Closure.Thms
import Silmaril.Proofs.Dwarf.Types.Entries.Bridge

/-! # Correspondence of resolved type entries and memory observations -/

public section
namespace Silmaril.Dwarf.Types.Entries

variable {c : Context} {src : Info.UnitId} {ref : Info.Reference} {g : Graph}
  {i expected : Nat} {key : Nat → Nat} {abi : ABI}

/-- The bound entry satisfies Info's independent uniqueness and position conditions. -/
theorem Context.link?_sound (h : c.link? src ref = some i) :
    ∃ t, c.targets[i]? = some t ∧ Info.Resolved c.catalog src ref t :=
  Proofs.Dwarf.Types.Entries.link h

/-- A present type ID comes from an actual DW_AT_type reference. -/
theorem Context.type?_sound {d : Info.Target} (h : c.type? d = some (some i)) :
    ∃ a r t, d.die.attribute 0x49 = some a ∧ a.reference? = some r ∧
      c.targets[i]? = some t ∧ Info.Resolved c.catalog d.owner.header.id r t :=
  Proofs.Dwarf.Types.Entries.type_link h

/-- The extracted member obeys the placement relation for its owning unit's version. -/
theorem Context.member?_sound {d : Info.Target} {bytes : Nat} {m : Member}
    (h : c.member? g bytes d = some m) :
    ∃ a n, c.attributes? d = some a ∧ g.bytes a.typeId = some n ∧
      a.Places (version d) c.origin bytes n m :=
  Proofs.Dwarf.Types.Entries.member h

/-- Each record ordinal has a matching child DIE, type link and versioned placement. -/
theorem Context.Reproduces.record_member {d : Info.Target} {k : RecordKind} {n j : Nat}
    {ms : List Member} {m : Member} (h : c.Reproduces g)
    (ht : c.targets[i]? = some d) (hg : g.lookup i = some (.record k n ms))
    (hm : ms[j]? = some m) :
    ∃ child a size, (children d)[j]? = some child ∧ c.type? child = some (some m.typeId) ∧
      c.attributes? child = some a ∧ g.bytes m.typeId = some size ∧
      a.Places (version child) c.origin n size m :=
  Proofs.Dwarf.Types.Entries.record_member h ht hg hm

/-- Unit structure, unique resolution, reproduction of every node and rooted IR correspondence. -/
theorem Context.verify_sound (h : c.verify src ref g key abi expected = .ok i) :
    c.Correct src ref g i key abi expected :=
  Proofs.Dwarf.Types.Entries.verify h

/-- Success gives both a checked type graph and exact field truth in compiler coordinates. -/
theorem Context.verifyField_sound {q : FieldQuery} {m : Location.Machine} {fb : Option Nat}
    (h : c.verifyField src ref g key abi expected q m fb = .ok true) :
    c.origin = .low ∧ (∃ root, c.Correct src ref g root key abi expected) ∧
      q.TrueAt abi expected m fb :=
  Proofs.Dwarf.Types.Entries.field h

/-- Extended layout verification also binds the root to a unique resolved DIE. -/
theorem Layout.verify_sound {ir : Layout.Compiler} {t : Layout.Table}
    (h : Layout.verify c src ref key ir expected = .ok (i, t)) :
    (∃ d, c.targets[i]? = some d ∧ Info.Resolved c.catalog src ref d) ∧
    t.Complies c ∧ t.Correct i key ir expected := by
  obtain ⟨hl, he, hc⟩ := Layout.verify_iff.mp h
  exact ⟨Context.link?_sound hl, Layout.extract_sound he, hc⟩

/-- Every present storage link has its own attribute and a uniquely resolved
target inside the automatic closure, including subrange index types. -/
theorem Closure.Table.Describes.resolves {t : Closure.Table} {d source : Info.Target}
    (h : t.Describes c) (hd : t.targets[i]? = some d) (hs : source ∈ Closure.sources d)
    (has : (source.die.attribute 0x49).isSome) :
    ∃ j : Nat, ∃ a r x, source.die.attribute 0x49 = some a ∧ a.reference? = some r ∧
      t.targets[j]? = some x ∧ Info.Resolved c.catalog source.owner.header.id r x := by
  obtain ⟨j, hj⟩ := h.present hd hs has
  rw [← h.1]
  exact ⟨j, Context.type?_sound hj⟩

end Silmaril.Dwarf.Types.Entries
