module

public import Silmaril.Dwarf.Bindings.Sections.Defs
public import Silmaril.Dwarf.Bindings.Trace.Thms
public import Silmaril.Dwarf.Bindings.CallData.Thms
public import Silmaril.Dwarf.Bindings.Globals.Thms
public import Silmaril.Dwarf.Bindings.Inline.Thms
public import Silmaril.Dwarf.Bindings.Projection.Thms
public import Silmaril.Dwarf.Bindings.Slice.Thms
import Silmaril.Dwarf.Location.Thms
import Silmaril.Proofs.Dwarf.Bindings.Sections

public section
namespace Silmaril.Dwarf.Bindings.SectionInputs

variable {src : SectionInputs} {t : Info.Target} {a : Info.Attribute}

/-- Compare the binding's reduced coverage at all PCs with the compiler's ranges. -/
theorem sameScope_iff (b : Binding) (actual : List Location.Span) :
    Location.sameScope b.locationScope actual = true ↔
      ∀ pc, (b.start.extent b.owner.code).Covers pc ↔ ∃ s ∈ actual, s.Contains pc := by
  simp only [Location.sameScope_iff, Location.SameScope, locationScope_iff]

theorem name_sound {ctx : Info.Context} {text : String}
    (ok : SectionInputs.name ctx t a = .ok text) :
    ∃ bs, Info.StringValue ctx t.owner a bs ∧ String.fromUTF8? ⟨bs.toArray⟩ = some text :=
  Proofs.Dwarf.Bindings.Sections.name_sound ok

theorem claim_sound {c : Location.Claim} (ok : src.claim t a = .ok c) :
    a.name = 2 ∧
    ((∃ bs, a.form = 0x18 ∧ a.value = .octets bs ∧ c = .expr bs) ∨
     (∃ ref bytes, SectionInputs.listRef t.owner .locations a = .ok ref ∧
       src.cursor t.owner.header.id
         (Location.ListKind.locations.sectionId (SectionInputs.version t.owner.header.version)) =
         .ok bytes ∧ c = .list bytes ref)) :=
  Proofs.Dwarf.Bindings.Sections.claim_sound ok

theorem ranges_sound {rs : Ranges} (ok : src.ranges t a = .ok rs) :
    ∃ ctx ref bytes base spans, src.context t.owner = .ok ctx ∧
      SectionInputs.listRef t.owner .ranges a = .ok ref ∧
      src.cursor t.owner.header.id (Location.ListKind.ranges.sectionId ctx.version) = .ok bytes ∧
      SectionInputs.initial ctx t.owner = .ok base ∧
      Location.decodeRanges ctx bytes ref base = .ok spans ∧
      Location.ValidRanges ctx.size spans ∧
      rs = spans.map (fun s => Span.mk s.lo s.hi) :=
  Proofs.Dwarf.Bindings.Sections.ranges_sound ok

theorem storage_iff (ls : Location.Locations) :
    src.storage t a = .ok ls ↔ ∃ c ctx base, src.claim t a = .ok c ∧
      src.context t.owner = .ok ctx ∧ SectionInputs.initial ctx t.owner = .ok base ∧
      c.resolve ctx base = .ok ls :=
  Proofs.Dwarf.Bindings.Sections.storage_iff ls

theorem checked_location {cat : Info.Catalog} {profile : Info.Profile} {id : DieId}
    {m : Location.Machine} {fb : Option Nat} {truth : Result (Observation Location.Expected)}
    (ok : validateDie cat profile src.tables src.storage id m fb truth = .ok ()) :
    ∃ b t a c ctx base ls expected, Projection.Describes cat src.tables id b ∧
      Info.AtDestination cat (.info id.object id.offset) t ∧ t.die.attribute 2 = some a ∧
      src.claim t a = .ok c ∧ src.context t.owner = .ok ctx ∧
      SectionInputs.initial ctx t.owner = .ok base ∧ c.resolve ctx base = .ok ls ∧
      b.owner.Active m.pc ∧ truth = .ok (b.observe expected) ∧
      Location.AtPCTrue b.locationScope ls m fb expected :=
  Proofs.Dwarf.Bindings.Sections.checked_location ok

end Silmaril.Dwarf.Bindings.SectionInputs
end
