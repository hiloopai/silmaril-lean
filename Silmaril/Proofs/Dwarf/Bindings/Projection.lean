module

public import Silmaril.Dwarf.Bindings.Projection.Defs
import Silmaril.Dwarf.Bindings.Local.Thms
import Silmaril.Dwarf.Bindings.Inheritance.Thms
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Projection
open Silmaril.Dwarf Silmaril.Dwarf.Bindings

variable {α β ε δ : Type}

private theorem bind_ok (r : Except ε α) (f : α → Except ε β) (v : β) :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

private theorem mapError_ok (r : Except ε α) (f : ε → δ) (v : α) :
    r.mapError f = .ok v ↔ r = .ok v := by
  cases r <;> simp [Except.mapError]

open Projection

variable {cat : Info.Catalog} {tables : LocalTables} {t s : Info.Target}

theorem target_sound {id : DieId} (ok : target cat id = .ok t) :
    Info.AtDestination cat (.info id.object id.offset) t :=
  Info.lookup_sound ((mapError_ok ..).mp ok)

theorem target_identity {id : DieId} (ok : target cat id = .ok t) : identity t = id := by
  have dest := target_sound ok
  have unit := (Info.selected_mem dest.1).2
  have die := (Info.selected_mem dest.2).2
  simp [Info.Destination.owns, Info.Destination.position] at unit die
  cases id
  simp_all [identity]

theorem code_sound {rs : Ranges} (ok : code tables t = .ok rs) :
    rs.Valid ∧ ∀ s ∈ rs, s.lo < 256 ^ t.owner.header.addressSize ∧
      s.hi ≤ 256 ^ t.owner.header.addressSize := by
  simp only [code, bind_ok] at ok
  obtain ⟨r, _, hr⟩ := ok
  split at hr
  · cases hr
    assumption
  · contradiction

theorem defining_sound (ok : defining t = .ok ()) :
    ∀ a, t.die.attribute 0x3c = some a → number a = .ok 0 := by
  intro a h
  simp only [defining, h, bind_ok] at ok
  obtain ⟨n, hn, ok⟩ := ok
  split at ok
  · simp [*]
  · contradiction

theorem parent_sound (ok : parent cat t = .ok s) :
    ∃ pos, t.die.parent = some pos ∧ pos < t.die.pos ∧
      s.owner.header.id = t.owner.header.id ∧
      Info.AtDestination cat (.info t.owner.header.id.objectId pos) s := by
  unfold parent at ok
  cases hp : t.die.parent <;> simp [hp, bind_ok] at ok
  obtain ⟨r, hr, h⟩ := ok
  split at h <;> simp_all [pure, Except.pure]
  exact target_sound hr

theorem source_sound (ok : source cat t = .ok s) :
    (link t.die = .ok none ∧ s = t) ∨
    (∃ r, link t.die = .ok (some r) ∧ Info.Resolved cat t.owner.header.id r s ∧
      s.die.tag = sourceTag t.die ∧ identity t ≠ identity s ∧ link s.die = .ok none) := by
  unfold source at ok
  split at ok
  · contradiction
  · simp only [bind_ok] at ok
    obtain ⟨r, hr, h⟩ := ok
    cases r with
    | none => exact .inl ⟨hr, (Except.ok.inj h).symm⟩
    | some ref =>
      simp only [bind_ok, mapError_ok] at h
      obtain ⟨u, hu, h⟩ := h
      split at h
      · contradiction
      · split at h
        · contradiction
        · simp only [bind_ok] at h
          obtain ⟨r', hr', h⟩ := h
          cases r' <;> simp_all [pure, Except.pure]
          · exact Info.resolve_iff.mp hu
          · contradiction

theorem owner_sound {n : Nat} {scope : Scope} (ok : owner cat tables n t = .ok scope) :
    OwnedBy cat tables t scope := by
  induction n generalizing t scope with
  | zero => contradiction
  | succ n ih =>
    simp only [owner, bind_ok] at ok
    obtain ⟨p, hp, _, defined, rs, hrs, src, hs, result⟩ := ok
    have step : Level cat tables t p src rs := ⟨hp, defined, hs, hrs⟩
    split at result
    · cases result
      exact .fn step (by assumption)
    · simp only [bind_ok] at result
      obtain ⟨q, hq, eq⟩ := result
      cases eq
      exact .block step (by assumption) (ih hq)
    · simp only [bind_ok] at result
      obtain ⟨q, hq, eq⟩ := result
      cases eq
      exact .inlineFn step (by assumption) (ih hq)
    · contradiction

theorem projectLocal_sound {profile : Info.Profile} {id : DieId} {b : Binding}
    (ok : projectLocal cat profile tables id = .ok b) :
    (∀ u ∈ cat.units, u.WellFormed profile) ∧ Describes cat tables id b := by
  unfold projectLocal at ok
  split at ok
  next checked =>
    refine ⟨fun u hu => Info.check_iff.mp (List.all_eq_true.mp checked u hu), ?_⟩
    simp only [binding, bind_ok] at ok
    obtain ⟨t, ht, k, hk, _, defined, ps, hs, h⟩ := ok
    split at h
    · contradiction
    · simp only [bind_ok] at h
      obtain ⟨n, hn, scope, ho, st, he, h⟩ := h
      split at h
      · cases h
        obtain ⟨links, unique⟩ := chain_sound hs
        exact ⟨t, ps, target_sound ht, target_identity ht, defined, hk, links, unique, rfl, hn, he,
          owner_sound ho, by assumption⟩
      · contradiction
  next => contradiction

theorem concreteStorage_sound
    {decode : Info.Target → Info.Attribute → Result Location.Locations}
    {id : DieId} {ls : Location.Locations}
    (ok : concreteStorage cat decode id = .ok ls) :
    ∃ t a, Info.AtDestination cat (.info id.object id.offset) t ∧
      ((t.die.attribute 2 = some a ∧ t.die.attribute 0x1c = none) ∨
       (t.die.attribute 2 = none ∧ t.die.attribute 0x1c = some a)) ∧ decode t a = .ok ls := by
  simp only [concreteStorage, bind_ok] at ok
  obtain ⟨t, ht, ok⟩ := ok
  cases hl : t.die.attribute 2 <;> cases hc : t.die.attribute 0x1c <;> simp [hl, hc] at ok
  · exact ⟨t, _, target_sound ht, .inr ⟨hl, hc⟩, ok⟩
  · exact ⟨t, _, target_sound ht, .inl ⟨hl, hc⟩, ok⟩

theorem validateDie_sound {profile : Info.Profile}
    {decode : Info.Target → Info.Attribute → Result Location.Locations} {id : DieId}
    {m : Location.Machine} {fb : Option Nat} {truth : Result (Observation Location.Expected)}
    (ok : validateDie cat profile tables decode id m fb truth = .ok ()) :
    (∀ u ∈ cat.units, u.WellFormed profile) ∧
    ∃ t b, Info.AtDestination cat (.info id.object id.offset) t ∧
      t.owner.header.addressSize = m.size.bytes ∧ Describes cat tables id b ∧
      LocalCorrect (.ok [b]) (.instanceId id) (concreteStorage cat decode) m fb truth := by
  simp only [validateDie, bind_ok, mapError_ok] at ok
  obtain ⟨t, ht, h⟩ := ok
  split at h
  · contradiction
  next eq =>
    simp only [bind_ok, mapError_ok] at h
    obtain ⟨b, hb, valid⟩ := h
    obtain ⟨well, desc⟩ := projectLocal_sound hb
    exact ⟨well, t, b, target_sound ht, Classical.byContradiction eq, desc,
      (validateLocal_iff ..).mp valid⟩

private theorem origin_ref {o : CallOrigin} (present : o ≠ .missing)
    (ok : callOrigin cat t = .ok o) :
    ∃ a r s, t.die.attribute 0x7f = some a ∧ a.reference? = some r ∧
      Info.Resolved cat t.owner.header.id r s ∧ originKind s = .ok o := by
  unfold callOrigin at ok
  split at ok
  · contradiction
  split at ok
  next a ha =>
    split at ok
    next r hr =>
      simp only [bind_ok, mapError_ok] at ok
      obtain ⟨u, hu, ok⟩ := ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      obtain ⟨_, _, kind⟩ := (bind_ok ..).mp ok
      exact ⟨a, r, u, ha, hr, Info.resolve_iff.mp hu, kind⟩
    next => contradiction
  next => cases ok; contradiction

theorem direct_origin {id : DieId} (ok : callOrigin cat t = .ok (.direct id)) :
    ∃ a r s, t.die.attribute 0x7f = some a ∧ a.reference? = some r ∧
      Info.Resolved cat t.owner.header.id r s ∧ s.die.tag = 0x2e ∧ identity s = id := by
  obtain ⟨a, r, u, ha, hr, hu, kind⟩ := origin_ref (by simp) ok
  refine ⟨a, r, u, ha, hr, hu, ?_⟩
  unfold originKind at kind
  split at kind <;> simp_all

theorem indirect_origin {id : DieId} (ok : callOrigin cat t = .ok (.indirect id)) :
    ∃ a r s, t.die.attribute 0x7f = some a ∧ a.reference? = some r ∧
      Info.Resolved cat t.owner.header.id r s ∧ s.die.tag ∈ [0x34, 0x05, 0x0d] ∧ identity s = id := by
  obtain ⟨a, r, u, ha, hr, hu, kind⟩ := origin_ref (by simp) ok
  refine ⟨a, r, u, ha, hr, hu, ?_⟩
  unfold originKind at kind
  split at kind <;> simp_all

theorem callAddress_sound {n pc : Nat} (ok : callAddress tables t n = .ok (some pc)) :
    ∃ a, t.die.attribute n = some a ∧ address tables t a = .ok pc ∧
      pc < 256 ^ t.owner.header.addressSize := by
  unfold callAddress at ok
  split at ok
  next a ha =>
    simp only [bind_ok] at ok
    obtain ⟨v, hv, ok⟩ := ok
    split at ok
    · cases ok
      exact ⟨a, ha, hv, by assumption⟩
    · contradiction
  next => cases ok

private theorem call_sound {id : DieId} {s : CallSite} (ok : call cat tables id = .ok s) :
    DescribesCall cat tables id s := by
  simp only [call, bind_ok] at ok
  obtain ⟨t, ht, h⟩ := ok
  split at h
  · contradiction
  next tagged =>
    simp only [bind_ok] at h
    obtain ⟨scope, ho, origin, hc, pc, hp, ret, hr, tail, hf, h⟩ := h
    split at h
    · cases h
      simp only [not_or, Decidable.not_not] at tagged
      exact ⟨t, target_sound ht, target_identity ht, rfl, tagged.1, tagged.2,
        owner_sound ho, hc, hp, hr, hf, by assumption⟩
    · contradiction

private theorem calls_sound {ids : List DieId} {rows : List CallSite}
    (ok : ids.mapM (call cat tables) = .ok rows) :
    rows.map CallSite.die = ids ∧ ∀ s ∈ rows, DescribesCall cat tables s.die s := by
  induction ids generalizing rows with
  | nil =>
    cases ok
    simp
  | cons id ids ih =>
    simp only [List.mapM_cons, bind_ok] at ok
    obtain ⟨s, hs, others, rest, eq⟩ := ok
    cases eq
    obtain ⟨order, describes⟩ := ih rest
    have found := call_sound hs
    have key : s.die = id := by obtain ⟨_, _, _, eq, _⟩ := found; exact eq
    simp [order, key, found]
    exact describes

theorem projectCalls_sound {profile : Info.Profile} {ids : List DieId} {rows : List CallSite}
    (ok : projectCalls cat profile tables ids = .ok rows) :
    (∀ u ∈ cat.units, u.WellFormed profile) ∧ ValidCalls rows ∧
    rows.map CallSite.die = ids ∧ ∀ s ∈ rows, DescribesCall cat tables s.die s := by
  unfold projectCalls at ok
  split at ok
  · contradiction
  next checked =>
    simp only [bind_ok] at ok
    obtain ⟨xs, hx, ok⟩ := ok
    split at ok
    · cases ok
      have units : cat.units.all (Info.DebugUnit.check profile) := by simpa using checked
      exact ⟨fun u hu => Info.check_iff.mp (List.all_eq_true.mp units u hu),
        by assumption, calls_sound hx⟩
    · contradiction

theorem validate_projected_call {profile : Info.Profile} {ids : List DieId} {key : CallKey}
    {truth : Result CallObservation}
    (ok : validateCall (projectCalls cat profile tables ids) key truth = .ok ()) :
    ∃ rows site callee, rows.map CallSite.die = ids ∧ ValidCalls rows ∧
      Unique rows (fun s => key.matches s = true) site ∧
      DescribesCall cat tables site.die site ∧ site.origin = .direct callee ∧
      truth = .ok (site.observe callee) := by
  obtain ⟨rows, site, callee, projected, valid, unique, direct, seen⟩ :=
    (validateCall_iff ..).mp ok
  obtain ⟨_, _, order, describes⟩ := projectCalls_sound projected
  exact ⟨rows, site, callee, order, valid, unique, describes site unique.1, direct, seen⟩

theorem coordinates_anchor {anchor : Anchor} {c : Coordinates}
    (ok : coordinates t anchor = .ok c) : c.anchor = anchor := by
  simp only [coordinates, bind_ok] at ok
  obtain ⟨_, _, _, _, _, _, _, _, eq⟩ := ok
  cases eq
  rfl

theorem validatePoint_sound {α : Type} [DecidableEq α] {profile : Info.Profile}
    {anchor : Anchor} {policy : FilePolicy} {files : Info.UnitId → Nat → Result α}
    {withColumn : Bool} {truth : Result (SourcePoint α)}
    (ok : validatePoint cat profile anchor policy files withColumn truth = .ok ()) :
    ∃ t c p, Info.AtDestination cat (.info anchor.die.object anchor.die.offset) t ∧
      t.owner.WellFormed profile ∧ (policy = .dwarf5Primary → t.owner.header.version = .v5) ∧
      coordinates t anchor = .ok c ∧ c.Denotes policy (files t.owner.header.id) withColumn p ∧
      p.anchor = anchor ∧ truth = .ok p := by
  simp only [validatePoint, bind_ok] at ok
  obtain ⟨u, hu, h⟩ := ok
  split at h
  · contradiction
  next checked =>
    split at h
    · contradiction
    next version =>
      simp only [bind_ok, Coordinates.compare_iff] at h
      obtain ⟨c, hc, p, den, matchPoint⟩ := h
      exact ⟨u, c, p, target_sound hu, Info.check_iff.mp (by simpa using checked),
        by grind, hc, den, den.2.1.symm.trans (coordinates_anchor hc), matchPoint⟩

end Silmaril.Proofs.Dwarf.Bindings.Projection
end
