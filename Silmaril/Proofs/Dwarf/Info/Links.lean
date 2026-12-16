module

public import Silmaril.Dwarf.Info.Links

public section
namespace Silmaril.Proofs.Dwarf.Info

open Silmaril.Dwarf.Info

theorem select_iff {α : Type} (what : String) (xs : List α) (test : α → Bool) (x : α) :
    select what xs test = .ok x ↔ Selected xs test x := by
  unfold select Selected
  generalize xs.filter test = ys
  cases ys with
  | nil => simp
  | cons a ys => cases ys <;> simp

theorem selected_mem {α : Type} {xs : List α} {test : α → Bool} {x : α}
    (s : Selected xs test x) : x ∈ xs ∧ test x := by
  apply List.mem_filter.mp
  rw [s]
  exact List.mem_cons_self

variable {cat : Catalog} {src : UnitId} {ref : Reference} {dst : Destination} {t : Target}

theorem lookup_sound (ok : cat.lookup dst = .ok t) : AtDestination cat dst t := by
  unfold Catalog.lookup at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      exact ⟨(select_iff "target unit" ..).mp (by assumption),
             (select_iff "DIE start" ..).mp (by assumption)⟩

theorem resolve_sound (ok : cat.resolve src ref = .ok t) : Resolved cat src ref t := by
  unfold Catalog.resolve at ok
  cases hs : select "source unit" cat.units (·.header.id == src) with
  | error err => simp [hs] at ok; contradiction
  | ok u =>
    cases hd : cat.destination src ref with
    | error err => simp [hs, hd] at ok; contradiction
    | ok dst =>
      simp [hs, hd] at ok
      exact ⟨u, dst, (select_iff ..).mp hs, hd, lookup_sound ok⟩

theorem target_mem (ok : AtDestination cat dst t) :
    t.owner ∈ cat.units ∧ dst.owns t.owner ∧ t.die ∈ t.owner.entries ∧
      dst.position t.owner = some t.die.pos := by
  obtain ⟨mem, owns⟩ := selected_mem ok.1
  obtain ⟨entry, eq⟩ := selected_mem ok.2
  exact ⟨mem, owns, entry, eq_of_beq eq⟩

/-- Includes completeness for the occurrence-based uniqueness requirement. -/
theorem resolve_iff : cat.resolve src ref = .ok t ↔ Resolved cat src ref t := by
  refine ⟨resolve_sound, ?_⟩
  rintro ⟨u, dst, hs, hd, ht, he⟩
  have srcOk := (select_iff "source unit" ..).mpr hs
  have unitOk := (select_iff "target unit" ..).mpr ht
  have dieOk := (select_iff "DIE start" ..).mpr he
  simp only [Catalog.resolve, srcOk, hd, bind, Except.bind, Catalog.lookup, unitOk, dieOk]

theorem sectionRelative_sound {n : Nat} (ok : Resolved cat src (.sectionRelative n) t) :
    t.owner ∈ cat.units ∧ t.owner.header.id.objectId = src.objectId ∧
    t.owner.header.id.space = .info ∧ t.owner.header.id.start ≤ n ∧ n < t.owner.header.stop ∧
    t.die ∈ t.owner.entries ∧ t.die.pos = n := by
  obtain ⟨u, dst, _, hd, target⟩ := ok
  simp only [Catalog.destination] at hd
  split at hd
  · contradiction
  · cases hd
    obtain ⟨mem, owns, entry, pos⟩ := target_mem target
    simp only [Destination.owns, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at owns
    exact ⟨mem, owns.1.1.1, owns.1.1.2, owns.1.2, owns.2, entry, (Option.some.inj pos).symm⟩

theorem unitRelative_sound {n : Nat} (ok : Resolved cat src (.unitRelative n) t) :
    t.owner.header.id = src ∧ t.die ∈ t.owner.entries ∧ t.die.pos = src.start + n := by
  obtain ⟨_, dst, _, hd, target⟩ := ok
  cases hd
  obtain ⟨_, owns, entry, pos⟩ := target_mem target
  exact ⟨eq_of_beq owns, entry, (Option.some.inj pos).symm⟩

theorem signature_sound {sig : Nat} (ok : Resolved cat src (.signature sig) t) :
    t.owner.header.id.objectId = src.objectId ∧ t.die ∈ t.owner.entries ∧
    ∃ n, t.owner.header.kind.primary = some (sig, n) ∧
      t.die.pos = t.owner.header.id.start + n := by
  obtain ⟨_, dst, _, hd, target⟩ := ok
  cases hd
  obtain ⟨_, owns, entry, pos⟩ := target_mem target
  unfold Destination.owns at owns
  unfold Destination.position at pos
  cases hp : t.owner.header.kind.primary with
  | none => simp [hp] at pos
  | some value =>
    obtain ⟨s, n⟩ := value
    simp [hp] at owns pos
    exact ⟨owns.1, entry, n, by simp [owns.2], pos.symm⟩

theorem splitPair_sound {id : Nat} {sk cu : DebugUnit} (ok : cat.splitPair id = .ok (sk, cu)) :
    Selected cat.units (·.header.kind == .skeleton id) sk ∧
    Selected cat.units (·.header.kind == .splitCompile id) cu ∧
    sk.header.id.objectId ≠ cu.header.id.objectId := by
  unfold Catalog.splitPair at ok
  cases hs : select "skeleton" cat.units (·.header.kind == .skeleton id) with
  | error err => rw [hs] at ok; contradiction
  | ok x =>
    cases hc : select "split compilation unit" cat.units (·.header.kind == .splitCompile id) with
    | error err => rw [hs, hc] at ok; contradiction
    | ok y =>
      rw [hs, hc] at ok
      by_cases same : x.header.id.objectId = y.header.id.objectId
      · simp [bind, Except.bind, same] at ok
      · simp [bind, Except.bind, same] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨(select_iff ..).mp hs, (select_iff ..).mp hc, same⟩

theorem supplementFor_sound {obj sup : Nat} (ok : cat.supplementFor obj = .ok sup) :
    cat.Paired obj sup := by
  unfold Catalog.supplementFor at ok
  cases hs : select "primary descriptor" cat.supplements (·.objectId == obj) with
  | error err => rw [hs] at ok; contradiction
  | ok x =>
    simp only [hs, bind, Except.bind] at ok
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · rename_i pr ck
        cases hd : select "supplement checksum" cat.supplements (Supplement.matches obj x.checksum) with
        | error err => rw [hd] at ok; contradiction
        | ok y =>
          simp only [hd] at ok
          split at ok
          · contradiction
          · split at ok
            · cases ok
              have sel := (select_iff ..).mp hd
              have m := (selected_mem sel).2
              simp [Supplement.matches] at m
              simp at pr ck
              exact ⟨x, y, (select_iff ..).mp hs, sel, pr.1, m.1.1, rfl, m.1.2, ck, m.2⟩
            · contradiction

theorem supplementary_sound {n : Nat} (ok : Resolved cat src (.supplementary n) t) :
    cat.Paired src.objectId t.owner.header.id.objectId ∧
    t.owner.header.id.space = .info ∧ t.die ∈ t.owner.entries ∧ t.die.pos = n := by
  obtain ⟨_, dst, _, hd, target⟩ := ok
  simp only [Catalog.destination] at hd
  split at hd
  · contradiction
  · cases hs : cat.supplementFor src.objectId with
    | error err => rw [hs] at hd; contradiction
    | ok obj =>
      rw [hs] at hd
      cases hd
      obtain ⟨_, owns, entry, pos⟩ := target_mem target
      simp only [Destination.owns, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at owns
      rw [owns.1.1.1]
      exact ⟨supplementFor_sound hs, owns.1.1.2, entry, (Option.some.inj pos).symm⟩

theorem checkLinks_sound (ok : cat.checkLinks = .ok ()) : cat.linked := by
  unfold Catalog.checkLinks at ok
  unfold Catalog.linked
  generalize cat.references = rs at *
  induction rs with
  | nil => simp
  | cons r rs ih =>
    cases hr : cat.resolve r.1 r.2 with
    | error err => simp [List.forM, hr] at ok; contradiction
    | ok t =>
      simp [List.forM, hr] at ok
      intro req mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨t, resolve_sound hr⟩
      · exact ih ok req tail

end Silmaril.Proofs.Dwarf.Info
