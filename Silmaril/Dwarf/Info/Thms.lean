module

public import Silmaril.Dwarf.Info.Defs
public import Silmaril.Dwarf.Info.Payload.Thms
import Silmaril.Proofs.Dwarf.Info.Tree
import Silmaril.Proofs.Dwarf.Info.Decode
import Silmaril.Proofs.Dwarf.Info.Links
import Silmaril.Proofs.Dwarf.Info.Strings
import Silmaril.Proofs.Dwarf.Info.Signature

/-! # Structural validation and unique reference resolution for DWARF 4/5 -/

public section
namespace Silmaril.Dwarf.Info

variable {p : Profile} {u : DebugUnit}

/-- Intersection of the attribute classes and the actual form classes. -/
theorem attributeClass_sound {v : Version} {n f : Nat} {c : Class}
    (ok : attributeClass p v n f = some c) :
    c ∈ classes p v n ∧ c ∈ formClasses v f := by
  unfold attributeClass at ok
  split at ok <;> try contradiction
  exact ⟨List.mem_of_find?_eq_some ok, List.contains_iff_mem.mp (List.find?_some ok)⟩

theorem check_iff : u.check p ↔ u.WellFormed p :=
  Proofs.Dwarf.Info.check_iff u

/-- No two entries overlap, including the root. -/
theorem entries_spans (wf : u.WellFormed p) :
    (∀ d ∈ u.entries, u.header.first ≤ d.pos ∧ d.pos < d.stop ∧ d.stop ≤ u.header.stop) ∧
    u.entries.Pairwise (fun a b => a.stop ≤ b.pos) :=
  Proofs.Dwarf.Info.entries_spans wf

theorem checkSection_iff (p : Profile) (obj : Nat) (s : Space) (lim pos : Nat)
    (us : List DebugUnit) :
    checkSection p obj s lim pos us ↔ Covers p obj s lim pos us :=
  Proofs.Dwarf.Info.checkSection_iff p obj s lim pos us

/-- Success entails presence of the source section and coverage through its exact end. -/
theorem decode_sound {e : Wire.Endian} {sections : Sections}
    {obj : Nat} {s : Space} {us : List DebugUnit}
    (ok : decode p e sections obj s = .ok us) :
    ∃ bytes, sections s.sectionId = some bytes ∧ Covers p obj s bytes.size 0 us ∧
      ∀ u ∈ us, u.header.Encoded e bytes :=
  Proofs.Dwarf.Info.decode_sound ok

theorem select_iff {α : Type} (what : String) (xs : List α) (test : α → Bool) (x : α) :
    select what xs test = .ok x ↔ Selected xs test x :=
  Proofs.Dwarf.Info.select_iff what xs test x

theorem selected_mem {α : Type} {xs : List α} {test : α → Bool} {x : α}
    (s : Selected xs test x) : x ∈ xs ∧ test x :=
  Proofs.Dwarf.Info.selected_mem s

variable {cat : Catalog} {src : UnitId} {ref : Reference} {dst : Destination} {t : Target}

theorem lookup_sound (ok : cat.lookup dst = .ok t) : AtDestination cat dst t :=
  Proofs.Dwarf.Info.lookup_sound ok

theorem target_mem (ok : AtDestination cat dst t) :
    t.owner ∈ cat.units ∧ dst.owns t.owner ∧ t.die ∈ t.owner.entries ∧
      dst.position t.owner = some t.die.pos :=
  Proofs.Dwarf.Info.target_mem ok

theorem resolve_sound (ok : cat.resolve src ref = .ok t) : Resolved cat src ref t :=
  Proofs.Dwarf.Info.resolve_sound ok

/-- Includes completeness for the occurrence-based uniqueness requirement. -/
theorem resolve_iff : cat.resolve src ref = .ok t ↔ Resolved cat src ref t :=
  Proofs.Dwarf.Info.resolve_iff

theorem sectionRelative_sound {n : Nat} (ok : Resolved cat src (.sectionRelative n) t) :
    t.owner ∈ cat.units ∧ t.owner.header.id.objectId = src.objectId ∧
    t.owner.header.id.space = .info ∧ t.owner.header.id.start ≤ n ∧ n < t.owner.header.stop ∧
    t.die ∈ t.owner.entries ∧ t.die.pos = n :=
  Proofs.Dwarf.Info.sectionRelative_sound ok

theorem unitRelative_sound {n : Nat} (ok : Resolved cat src (.unitRelative n) t) :
    t.owner.header.id = src ∧ t.die ∈ t.owner.entries ∧ t.die.pos = src.start + n :=
  Proofs.Dwarf.Info.unitRelative_sound ok

theorem signature_sound {sig : Nat} (ok : Resolved cat src (.signature sig) t) :
    t.owner.header.id.objectId = src.objectId ∧ t.die ∈ t.owner.entries ∧
    ∃ n, t.owner.header.kind.primary = some (sig, n) ∧
      t.die.pos = t.owner.header.id.start + n :=
  Proofs.Dwarf.Info.signature_sound ok

theorem splitPair_sound {id : Nat} {sk cu : DebugUnit} (ok : cat.splitPair id = .ok (sk, cu)) :
    Selected cat.units (·.header.kind == .skeleton id) sk ∧
    Selected cat.units (·.header.kind == .splitCompile id) cu ∧
    sk.header.id.objectId ≠ cu.header.id.objectId :=
  Proofs.Dwarf.Info.splitPair_sound ok

theorem supplementFor_sound {obj sup : Nat} (ok : cat.supplementFor obj = .ok sup) :
    cat.Paired obj sup :=
  Proofs.Dwarf.Info.supplementFor_sound ok

theorem supplementary_sound {n : Nat} (ok : Resolved cat src (.supplementary n) t) :
    cat.Paired src.objectId t.owner.header.id.objectId ∧
    t.owner.header.id.space = .info ∧ t.die ∈ t.owner.entries ∧ t.die.pos = n :=
  Proofs.Dwarf.Info.supplementary_sound ok

theorem checkLinks_sound (ok : cat.checkLinks = .ok ()) : cat.linked :=
  Proofs.Dwarf.Info.checkLinks_sound ok

theorem checkedReference {u : DebugUnit} {d : Die} {a : Attribute}
    (ok : cat.checkLinks = .ok ()) (hu : u ∈ cat.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (hr : a.reference? = some ref) :
    ∃ target, Resolved cat u.header.id ref target := by
  apply checkLinks_sound ok (u.header.id, ref)
  simp only [Catalog.references, List.mem_flatMap, List.mem_filterMap]
  exact ⟨u, hu, d, hd, a, ha, by simp [hr]⟩

/-- The source bytes match through the terminating NUL. -/
theorem stringAt_sound {sections : Sections} {off : Wire.Offset} {bs : List UInt8}
    (ok : stringAt sections off = .ok bs) :
    ∃ data, sections off.sectionId = some data ∧ CStringAt data off.value bs :=
  Proofs.Dwarf.Info.stringAt_sound ok

/-- No indexed lookup can consume bytes from the following contribution. -/
theorem stringOffset_sound {table : StringOffsets} {e : Wire.Endian} {i off : Nat}
    (ok : table.read e i = .ok off) : table.Entry e i off :=
  Proofs.Dwarf.Info.stringOffset_sound ok

theorem string_sound {ctx : Context} {a : Attribute} {bs : List UInt8}
    (ok : ctx.string u a = .ok bs) : StringValue ctx u a bs :=
  Proofs.Dwarf.Info.string_sound ok

theorem checkStrings_sound {ctx : Context} {u : DebugUnit} {d : Die} {a : Attribute}
    (ok : ctx.checkStrings = .ok ()) (hu : u ∈ ctx.catalog.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (hc : Class.string ∈ formClasses u.header.version a.form) :
    ∃ bs, StringValue ctx u a bs :=
  Proofs.Dwarf.Info.checkStrings_sound ok hu hd ha hc

theorem scalar_sound {id : UnitId} {d : Die} {s : Scalar}
    (ok : cat.scalar id d = .ok s) : HasScalar cat id d s :=
  Proofs.Dwarf.Info.scalar_sound ok

theorem signatureSource_sound {f source : Target}
    (ok : cat.signatureSource f = .ok source) : SignatureSource cat f source :=
  Proofs.Dwarf.Info.signatureSource_sound ok

theorem observe_sound {ctx : Context} {id : UnitId} {n : Nat} {sig : Signature}
    (ok : ctx.observe id n = .ok sig) : Agrees ctx id n sig :=
  Proofs.Dwarf.Info.observe_sound ok

/-- Every expected scalar has a corresponding resolved base-type DIE. -/
theorem validateSignature_sound {ctx : Context} {id : UnitId} {n : Nat} {sig : Signature}
    (ok : ctx.validateSignature id n sig = .ok ()) : Agrees ctx id n sig :=
  Proofs.Dwarf.Info.validateSignature_sound ok

/-- Successful comparisons cannot certify conflicting descriptions. -/
theorem validateSignature_iff (ctx : Context) (id : UnitId) (n : Nat) (sig : Signature) :
    ctx.validateSignature id n sig = .ok () ↔ ctx.observe id n = .ok sig := by
  unfold Context.validateSignature
  cases ctx.observe id n <;> simp

theorem validateSignature_unique {ctx : Context} {id : UnitId} {n : Nat} {a b : Signature}
    (ha : ctx.validateSignature id n a = .ok ()) (hb : ctx.validateSignature id n b = .ok ()) :
    a = b :=
  Except.ok.inj (((validateSignature_iff ..).mp ha).symm.trans ((validateSignature_iff ..).mp hb))

end Silmaril.Dwarf.Info
