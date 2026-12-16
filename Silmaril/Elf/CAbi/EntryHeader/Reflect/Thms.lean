module

public import Silmaril.Elf.CAbi.EntryHeader.Reflect.Defs
public import Silmaril.Prelude.CReflect.Projection

public section
namespace Silmaril.Elf.CAbi.EntryHeader

open ScalarABI (Target)

theorem check?_iff (k : Kind) (h : k.Source) :
    (check? k h).isSome ↔ k.Fits h := by
  unfold check?
  split <;> simp_all
  assumption

theorem check?_raw {k : Kind} {src : k.Source} {v : Checked k} (h : check? k src = some v) :
    v.raw = src := by
  unfold check? at h
  split at h <;> cases h
  rfl

theorem Kind.limit_eq (k : Kind) (f : k.fields.Index) :
    Word.limit (k.wide f) = 256 ^ (k.slice f).2 := by
  cases k <;> cases f <;> rfl

theorem Kind.fits_iff (k : Kind) (h : k.Source) :
    k.Fits h ↔ ∀ f, k.value h f < 256 ^ (k.slice f).2 := by
  constructor
  · intro e f; simpa only [CReflect.Slots.from_to, limit_eq] using e (k.fields.toFin f)
  · intro e i; rw [limit_eq]; exact e _

theorem Word.toNat_pack (wide : Bool) (n : Nat) (p : n < limit wide) :
    toNat wide (pack wide n p) = n := by cases wide <;> rfl

/-- Every reflected scalar recovers exactly the natural number in the original record. -/
theorem Checked.value_eq {k : Kind} (h : Checked k) (f : k.fields.Index) :
    Word.toNat (k.wide f) (h.getField f) = k.value h.raw f :=
  Word.toNat_pack _ _ _

theorem program_geometry (abi : Target) :
    (layoutIn abi (Checked .program)).toPair = (56, abi.wide.align) := by cases abi <;> rfl

theorem section_geometry (abi : Target) :
    (layoutIn abi (Checked .sectionHeader)).toPair = (64, abi.wide.align) := by cases abi <;> rfl

theorem Kind.projection (k : Kind) (abi : Target) (f : k.fields.Index) :
    let p := (CReflect.bindingIn abi (Checked k)).field (0 : Fin 1) f
    (p.offset, p.node.layout.size) = k.slice f := by
  cases k <;> cases abi <;> cases f <;> rfl

end Silmaril.Elf.CAbi.EntryHeader
