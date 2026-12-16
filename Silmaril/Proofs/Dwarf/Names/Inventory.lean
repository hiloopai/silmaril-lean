module

public import Silmaril.Dwarf.Names.Inventory.Defs
import Silmaril.Dwarf.Names.Links.Thms
import Silmaril.Dwarf.Names.Index.Thms
import Silmaril.Proofs.Dwarf.Names.Links
import Silmaril.Proofs.Dwarf.Names.Check
import Silmaril.Proofs.Dwarf.Names.Lookup

/-! # Exactness of inventory comparison for linked contributions -/

public section
namespace Silmaril.Proofs.Dwarf.Names.Inventory
open Silmaril.Dwarf Silmaril.Dwarf.Names.Index Silmaril.Dwarf.Names.Links
open Silmaril.Dwarf.Names.Inventory
open Silmaril.Proofs.Dwarf.Names.Links (step each)

theorem required (fs : List Fact) (k : Key) : k ∈ expected fs ↔ Required fs k := by
  unfold expected Required
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, hk⟩
    split at hk
    next he =>
      obtain ⟨bs, hb, rfl⟩ := List.mem_map.mp hk
      exact ⟨f, hf, he, hb, rfl⟩
    next => simp at hk
  · rintro ⟨f, hf, he, hb, eq⟩
    refine ⟨f, hf, ?_⟩
    rw [ite_eq_left he]
    exact List.mem_map.mpr ⟨k.name, hb, eq⟩

variable {tabs : List Table} {cat : Info.Catalog} {obj : Nat} {c : Context}

private theorem member (a : Claim) :
    a ∈ claims tabs ↔ a.tab ∈ tabs ∧ a.entry ∈ a.tab.lookup a.name := by
  simp only [claims, List.mem_flatMap, List.mem_map, Table.lookup_iff]
  constructor
  · rintro ⟨tab, ht, g, hg, x, hx, rfl⟩
    exact ⟨ht, g, hg, rfl, hx⟩
  · rintro ⟨ht, g, hg, eq, hx⟩
    exact ⟨a.tab, ht, g, hg, a.entry, hx, by rw [eq]⟩

private theorem collected {xs : List Claim} {ks : List Key} (ok : collect cat obj xs = .ok ks)
    (k : Key) : k ∈ ks ↔ ∃ a ∈ xs, ∃ u, Identifies cat obj a.entry.owner u ∧ a.key u = k := by
  induction xs generalizing ks with
  | nil => cases Except.ok.inj ok; simp
  | cons a xs ih =>
    obtain ⟨u, hu, h⟩ := step ok
    obtain ⟨ys, hy, h⟩ := step h
    cases Except.ok.inj h
    rw [List.mem_cons, ih hy]
    constructor
    · rintro (rfl | ⟨b, hb, v, hv, eq⟩)
      · exact ⟨a, by simp, u, owner_iff.mp hu, rfl⟩
      · exact ⟨b, List.mem_cons_of_mem a hb, v, hv, eq⟩
    · rintro ⟨b, hb, v, hv, eq⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · cases Except.ok.inj (hu.symm.trans (owner_iff.mpr hv))
        exact .inl eq.symm
      · exact .inr ⟨b, hb, v, hv, eq⟩

theorem projected {ks : List Key} (links : ∀ tab ∈ tabs, Linked c obj tab)
    (ok : collect c.info.catalog obj (claims tabs) = .ok ks) (k : Key) :
    k ∈ ks ↔ Found c obj tabs k := by
  rw [collected ok k]
  constructor
  · rintro ⟨a, ha, u, hu, rfl⟩
    obtain ⟨ht, hx⟩ := (member a).mp ha
    obtain ⟨t, hd⟩ := (links _ ht).lookup hx
    have he := Except.ok.inj ((owner_iff.mpr hu).symm.trans (owner_iff.mpr hd.1.1))
    exact ⟨a.tab, ht, a.entry, hx, t, hd, congrArg (·.header.id) he, rfl, rfl⟩
  · rintro ⟨tab, ht, x, hx, t, hd, hu, ho, hg⟩
    refine ⟨⟨tab, k.name, x⟩, (member _).mpr ⟨ht, hx⟩, t.owner, hd.1.1, ?_⟩
    simp only [Claim.key, ← hu, ← ho, ← hg]

theorem verified {keys : List Key} {fuel : Nat} (ok : verify c obj tabs keys fuel = .ok ()) :
    (∀ tab ∈ tabs, Linked c obj tab) ∧ ∀ k, Found c obj tabs k ↔ k ∈ keys := by
  unfold verify at ok
  obtain ⟨_, ha, h⟩ := step ok
  have links : ∀ tab ∈ tabs, Linked c obj tab := fun tab ht => check_sound (each ha tab ht)
  obtain ⟨actual, hc, h⟩ := step h
  split at h
  next he =>
    exact ⟨links, fun k => (projected links hc k).symm.trans ((validate_iff ..).mp he k)⟩
  next => cases h

theorem facts {fs : List Fact} {fuel : Nat} (ok : verifyFacts c obj tabs fs fuel = .ok ()) :
    (∀ f ∈ fs, Info.knownTag .v5 f.tag) ∧ (∀ tab ∈ tabs, Linked c obj tab) ∧
      ∀ k, Found c obj tabs k ↔ Required fs k := by
  unfold verifyFacts at ok
  split at ok
  next tags =>
    obtain ⟨links, keys⟩ := verified ok
    exact ⟨List.all_eq_true.mp tags, links, fun k => (keys k).trans (required fs k)⟩
  next => cases ok

end Silmaril.Proofs.Dwarf.Names.Inventory
