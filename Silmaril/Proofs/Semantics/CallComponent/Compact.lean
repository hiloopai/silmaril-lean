module

public import Silmaril.Semantics.CallComponent.Compact.Defs

public section

namespace Silmaril.Semantics.CallComponent.CompactCut.Proofs

variable {α : Type}

private theorem fresh_iff [BEq α] [LawfulBEq α] [Hashable α] (seen : Std.HashSet α)
    (keys : List α) : fresh seen keys = true ↔ keys.Nodup ∧ ∀ key ∈ keys, key ∉ seen := by
  induction keys generalizing seen with
  | nil => simp [fresh]
  | cons key rest ih =>
    simp only [fresh, Std.HashSet.contains_iff_mem, List.nodup_cons, List.forall_mem_cons]
    by_cases h : key ∈ seen
    · simp [h]
    · rw [ite_eq_right h, ih]
      simp only [h, not_false_eq_true, true_and, Std.HashSet.mem_insert, not_or, beq_iff_eq]
      constructor
      · rintro ⟨distinct, outside⟩
        exact ⟨⟨fun mem => (outside key mem).1 rfl, distinct⟩, fun a ha => (outside a ha).2⟩
      · rintro ⟨⟨notMem, distinct⟩, outside⟩
        refine ⟨distinct, fun a ha => ⟨?_, outside a ha⟩⟩
        intro equal
        exact notMem (equal ▸ ha)

private theorem distinct_iff [BEq α] [LawfulBEq α] [Hashable α] (keys : List α) :
    distinct keys = true ↔ keys.Nodup := by
  simp [distinct, fresh_iff]

private theorem subset_iff [BEq α] [LawfulBEq α] [Hashable α] (left right : List α) :
    subset left right = true ↔ left ⊆ right := by
  change _ ↔ ∀ key ∈ left, key ∈ right
  simp [subset, List.all_eq_true]

private theorem sameKeys_iff [BEq α] [LawfulBEq α] [Hashable α] (left right : List α) :
    sameKeys left right = true ↔ ∀ key, key ∈ left ↔ key ∈ right := by
  rw [sameKeys, Bool.and_eq_true, subset_iff, subset_iff]
  exact ⟨fun ⟨forward, reverse⟩ key => ⟨@forward key, @reverse key⟩,
    fun same => ⟨fun {key} h => (same key).mp h, fun {key} h => (same key).mpr h⟩⟩

theorem check_iff {Kind : Type} {c : CompactCut} {g : Graph String String Kind} :
    c.check g = true ↔ c.Valid g := by
  simp only [check, Bool.and_eq_true, distinct_iff, subset_iff, sameKeys_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nodes, sites⟩, callers⟩, members⟩, known⟩, names⟩,
      targets⟩, entries⟩, imports⟩, ingress⟩, unique⟩
    exact ⟨⟨nodes, sites, fun _ hr => callers (List.mem_map_of_mem hr)⟩,
      members, known, names, targets, entries, imports, ingress, unique⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.graph.1, h.graph.2.1⟩, by
      intro caller inMap
      obtain ⟨row, inGraph, rfl⟩ := List.mem_map.mp inMap
      exact h.graph.2.2 row inGraph⟩, h.members⟩, h.knownMembers⟩, h.names⟩,
      h.entryTargets⟩, h.entries⟩, h.imports⟩, h.ingress⟩, h.uniqueIngress⟩

private theorem mem_expectedOpenIngress {Kind : Type} {members : List String}
    {g : Graph String String Kind} {site : SiteKey} :
    site ∈ expectedOpenIngress members g ↔ members ≠ [] ∧
      ∃ row ∈ g.sites, row.origin.caller ∉ members ∧ row.openTargets = true ∧
        row.origin.key = site := by
  cases members with
  | nil => simp [expectedOpenIngress]
  | cons hd tl =>
    simp [expectedOpenIngress, List.mem_map, List.mem_filter, and_assoc]

theorem wildcard_covers {Kind : Type} {c : CompactCut} {g : Graph String String Kind}
    (valid : c.Valid g) {port : OpenIngress} (named : port ∈ c.openIngress) {target : String}
    (member : target ∈ c.component.members) :
    ∃ row ∈ g.sites, row.origin.key = port.fromSite ∧
      row.origin.caller ∉ c.component.members ∧ target ∈ c.component.members ∧
      row.Admits target := by
  have found := (valid.ingress port.fromSite).mp (List.mem_map_of_mem named)
  obtain ⟨_, row, listed, outside, opened, key⟩ := mem_expectedOpenIngress.mp found
  exact ⟨row, listed, key, outside, member, .inr opened⟩

theorem incoming {Kind : Type} {c : CompactCut} {g : Graph String String Kind}
    (valid : c.Valid g) {e : Event String String Kind} (event : g.Admits e)
    (outside : e.origin.caller ∉ c.component.members) (inside : e.target ∈ c.component.members) :
    c.component.HasEntry (some e.origin.key) e.target ∨
      ∃ port ∈ c.openIngress, port.fromSite = e.origin.key := by
  obtain ⟨row, listed, origin, admitted⟩ := event
  have callerOutside : row.origin.caller ∉ c.component.members := origin ▸ outside
  by_cases known : e.target ∈ row.targets
  · left
    have crosses : (row.origin.key, e.target) ∈ expectedEntries c.component.members g := by
      apply List.mem_flatMap.mpr
      refine ⟨row, listed, ?_⟩
      simp [Std.HashSet.contains_ofList, callerOutside, known, inside]
    have found := (valid.entries _).mpr crosses
    obtain ⟨port, portMem, hs⟩ := List.mem_filterMap.mp found
    cases src : port.fromSite with
    | none => simp [src] at hs
    | some key =>
      simp only [src, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      exact ⟨port, portMem, by simp [src, hs.1, origin], hs.2⟩
  · right
    have opened := admitted.resolve_left known
    have nonempty : c.component.members ≠ [] := fun h => by simp [h] at inside
    have required := mem_expectedOpenIngress.mpr ⟨nonempty, row, listed, callerOutside, opened, rfl⟩
    simpa only [ingressKeys, List.mem_map, origin] using (valid.ingress _).mpr required

end Silmaril.Semantics.CallComponent.CompactCut.Proofs
