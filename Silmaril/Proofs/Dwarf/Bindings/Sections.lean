module

public import Silmaril.Dwarf.Bindings.Sections.Defs
import Silmaril.Dwarf.Bindings.Projection.Thms
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Location.Thms

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Sections
open Silmaril.Dwarf Silmaril.Dwarf.Bindings

variable {α β ε δ : Type}

private theorem bind_ok (r : Except ε α) (f : α → Except ε β) (v : β) :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

private theorem mapError_ok (r : Except ε α) (f : ε → δ) (v : α) :
    r.mapError f = .ok v ↔ r = .ok v := by
  cases r <;> simp [Except.mapError]

variable {src : SectionInputs} {t : Info.Target} {a : Info.Attribute}

theorem name_sound {ctx : Info.Context} {text : String}
    (ok : SectionInputs.name ctx t a = .ok text) :
    ∃ bs, Info.StringValue ctx t.owner a bs ∧ String.fromUTF8? ⟨bs.toArray⟩ = some text := by
  simp only [SectionInputs.name, bind_ok, mapError_ok] at ok
  obtain ⟨bs, read, h⟩ := ok
  split at h
  · contradiction
  · cases h
    exact ⟨bs, Info.string_sound read, by assumption⟩

theorem claim_sound {c : Location.Claim} (ok : src.claim t a = .ok c) :
    a.name = 2 ∧
    ((∃ bs, a.form = 0x18 ∧ a.value = .octets bs ∧ c = .expr bs) ∨
     (∃ ref bytes, SectionInputs.listRef t.owner .locations a = .ok ref ∧
       src.cursor t.owner.header.id
         (Location.ListKind.locations.sectionId (SectionInputs.version t.owner.header.version)) =
         .ok bytes ∧ c = .list bytes ref)) := by
  unfold SectionInputs.claim at ok
  split at ok
  · contradiction
  next named =>
    refine ⟨Classical.byContradiction named, ?_⟩
    split at ok
    next form =>
      split at ok
      next bs value =>
        cases ok
        exact .inl ⟨bs, form, value, rfl⟩
      next => contradiction
    next =>
      simp only [bind_ok] at ok
      obtain ⟨ref, hr, bytes, hb, eq⟩ := ok
      cases eq
      exact .inr ⟨ref, bytes, hr, hb, rfl⟩

theorem ranges_sound {rs : Ranges} (ok : src.ranges t a = .ok rs) :
    ∃ ctx ref bytes base spans, src.context t.owner = .ok ctx ∧
      SectionInputs.listRef t.owner .ranges a = .ok ref ∧
      src.cursor t.owner.header.id (Location.ListKind.ranges.sectionId ctx.version) = .ok bytes ∧
      SectionInputs.initial ctx t.owner = .ok base ∧
      Location.decodeRanges ctx bytes ref base = .ok spans ∧
      Location.ValidRanges ctx.size spans ∧
      rs = spans.map (fun s => Span.mk s.lo s.hi) := by
  simp only [SectionInputs.ranges, bind_ok, mapError_ok] at ok
  obtain ⟨ctx, hc, ref, hr, bytes, hb, base, hi, spans, hs, eq⟩ := ok
  exact ⟨ctx, ref, bytes, base, spans, hc, hr, hb, hi, hs,
    Location.decodeRanges_valid _ _ _ _ _ hs, (Except.ok.inj eq).symm⟩

theorem storage_iff (ls : Location.Locations) :
    src.storage t a = .ok ls ↔ ∃ c ctx base, src.claim t a = .ok c ∧
      src.context t.owner = .ok ctx ∧ SectionInputs.initial ctx t.owner = .ok base ∧
      c.resolve ctx base = .ok ls := by
  simp only [SectionInputs.storage, bind_ok, mapError_ok]
  grind

theorem checked_location {cat : Info.Catalog} {profile : Info.Profile} {id : DieId}
    {m : Location.Machine} {fb : Option Nat} {truth : Result (Observation Location.Expected)}
    (ok : validateDie cat profile src.tables src.storage id m fb truth = .ok ()) :
    ∃ b t a c ctx base ls expected, Projection.Describes cat src.tables id b ∧
      Info.AtDestination cat (.info id.object id.offset) t ∧ t.die.attribute 2 = some a ∧
      src.claim t a = .ok c ∧ src.context t.owner = .ok ctx ∧
      SectionInputs.initial ctx t.owner = .ok base ∧ c.resolve ctx base = .ok ls ∧
      b.owner.Active m.pc ∧ truth = .ok (b.observe expected) ∧
      Location.AtPCTrue b.locationScope ls m fb expected := by
  obtain ⟨_, _, b, _, _, desc, xs, row, e, ls, rows, _, unique, active, ht, hl, agrees⟩ :=
    validateDie_sound ok
  have hb : row = b := by simpa [← Except.ok.inj rows] using unique.1
  subst row
  have idEq : b.entity.die = id := of_decide_eq_true unique.2.1.1
  rw [idEq] at hl
  obtain ⟨t, a, dest, found, decoded⟩ := concreteStorage_sound hl
  obtain ⟨c, ctx, base, hc, hctx, hbase, resolve⟩ := (storage_iff ls).mp decoded
  have named := (claim_sound hc).1
  have attr : t.die.attribute 2 = some a := by
    rcases found with ⟨loc, _⟩ | ⟨_, constant⟩
    · exact loc
    · have := List.find?_some constant
      simp [named] at this
  exact ⟨b, t, a, c, ctx, base, ls, e, desc, dest, attr, hc, hctx, hbase, resolve,
    active, ht, agrees⟩

end Silmaril.Proofs.Dwarf.Bindings.Sections
end
