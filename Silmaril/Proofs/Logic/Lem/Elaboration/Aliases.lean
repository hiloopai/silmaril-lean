module

public import Silmaril.Logic.Lem.Elaboration.Layout.Defs

/-! Lexical identity of immediate and forward spellings. -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs

variable {s u : Scope} {t : Surface.Target} {y : String} {p : Publication}

theorem spec_alias_iff : s.specAlias y ↔
    y ∈ s.aliases ∧ ∃ x, s.visible.values.lookup y = some (s.key x) ∧
      s.exports.values.lookup y = some (s.key x) ∧
      ((s.pending.lookup x).isSome ∨ (s.pendingFamilies.lookup x).isSome ∨
        (s.visible.unavailableAt (s.key x)).isSome) := by
  simp only [Scope.specAlias, Scope.promised, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    Option.any_eq_true, beq_iff_eq, or_assoc]
  constructor
  · rintro ⟨mem, k, found, ⟨eq, exported⟩, g⟩
    exact ⟨mem, _, found.trans (congrArg some eq), exported.trans (congrArg some eq),
      g.imp_right (Or.imp_right fun h => eq ▸ h)⟩
  · rintro ⟨mem, x, found, exported, g⟩
    refine ⟨mem, s.key x, found, ?_⟩
    simpa [Scope.key, List.getLast?_append] using And.intro exported g

theorem inactive_effect {t s node names v js} (off : active t node = false)
    (hs : reservations s node = some names) (act : Action t s node v js) :
    v = s.skip node names ∧ js = [] := by
  cases act with
  | inactive _ h => cases Option.some.inj (hs.symm.trans h); exact ⟨rfl, rfl⟩
  | install _ h => cases h.symm.trans off
  | value h => cases h.symm.trans off
  | claim h => cases h.symm.trans off
  | inactiveClaim => cases hs
  | modules | «alias» | scopedSpec | spec => cases off

theorem inactive_spec_alias {ts b n e jobs}
    (off : selected t ts = false) (rhs : bindingRhs b = some (n, e)) (h : s.specAlias n.val) :
    Action t s (.value (.plain ts b)) u jobs ↔ u = s.advance s ∧ jobs = [] := by
  have inactive : active t (.value (.plain ts b)) = false := off
  have names : reservations s (.value (.plain ts b)) = some [] := by
    simp [reservations, plainReservations, rhs, h]
  constructor
  · intro a
    cases a with
    | install _ on => cases inactive.symm.trans on
    | value on => cases off.symm.trans on
    | inactive _ g _ => cases Option.some.inj (names.symm.trans g); exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .inactive inactive names rfl

private theorem lookup_names {ks : List (String × Key)} {k : Key}
    (nd : (ks.map Prod.fst).Nodup) (mem : (y, k) ∈ ks) : ks.lookup y = some k := by
  induction ks with
  | nil => cases mem
  | cons pair rest ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · simp
    · have ⟨diff, unique⟩ := List.nodup_cons.mp nd
      have ne : y ≠ pair.1 := fun eq => diff (eq ▸ List.mem_map_of_mem (f := Prod.fst) hm)
      obtain ⟨z, k⟩ := pair
      change y ≠ z at ne
      simp [List.lookup_cons, beq_false_of_ne ne, ih unique hm]

private theorem lookup_miss {ks : List (String × Key)} (notHere : y ∉ ks.map Prod.fst) :
    ks.lookup y = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair mem
  exact bne_iff_ne.mpr (fun eq => notHere (eq.symm ▸ List.mem_map_of_mem (f := Prod.fst) mem))

theorem alias_names {d k} (valid : p.valid s)
    (mem : (y, k) ∈ p.aliases ∨ ∃ x, (y, x) ∈ p.pendingAliases ∧ k = s.key x) :
    let out := s.install p d
    y ∈ out.aliases ∧ out.visible.values.lookup y = some k ∧
      out.exports.values.lookup y = some k := by
  have nd : p.spellings.Nodup := by
    simp only [Publication.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    grind
  let names := p.aliases.map Prod.fst ++ p.pendingAliases.map Prod.fst
  let front := p.values ++ p.families
  let back := (p.pendingFamily.toList.flatMap fun (z, ascii, _) => z :: ascii.toList) ++
    (p.pending.toList.flatMap fun (z, ascii, _) => z :: ascii.toList) ++
    (p.unavailable.toList.flatMap fun (z, ascii, _) => z :: ascii.toList) ++
    p.qualifiedUnavailable.toList.map Prod.fst ++ p.unavailableAliases.map Prod.fst
  have nd' : (front ++ names ++ back).Nodup := by
    simpa only [front, names, back, List.append_assoc] using
      (List.nodup_append.mp (show (_ ++ p.forwardSpec.toList.flatMap (fun (x, z) => x :: z.toList)).Nodup from nd)).1
  let entries := p.aliases ++ p.pendingAliases.map fun (z, a) => (z, s.key a)
  have tags : entries.map Prod.fst = names := by simp [entries, names, Function.comp_def]
  have added : (y, k) ∈ entries := by
    rcases mem with h | ⟨x, h, rfl⟩
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := fun (z, a) => (z, s.key a)) h)
  have here : y ∈ names := tags ▸ List.mem_map_of_mem (f := Prod.fst) added
  obtain ⟨first, _, last⟩ := List.nodup_append.mp nd'
  obtain ⟨_, unique, diff⟩ := List.nodup_append.mp first
  have miss : y ∉ front := fun g => diff _ g _ here rfl
  have other : y ∉ back := fun g => last _ (List.mem_append_right _ here) _ g rfl
  have got := lookup_names (tags.symm ▸ unique) added
  let primary := p.qualifiedUnavailable.toList.map Prod.fst ++ p.values ++ p.families ++
    p.unavailable.toList.map Prod.fst
  have noPrimary : ((primary.map fun z => (z, s.key z)).lookup y) = none := by
    apply lookup_miss
    simp only [List.map_map, Function.comp_def, List.map_id']
    simp only [front, primary, back, List.mem_append, not_or] at miss other ⊢
    refine ⟨⟨⟨other.1.2, miss.1⟩, miss.2⟩, ?_⟩
    intro g
    obtain ⟨⟨z, a, sig⟩, h, rfl⟩ := List.mem_map.mp g
    exact other.1.1.2 (List.mem_flatMap.mpr ⟨(z, a, sig), h, List.mem_cons_self ..⟩)
  dsimp only [entries] at got tags
  simp only [List.lookup_append] at got
  simp only [List.map_append] at tags
  dsimp only [primary] at noPrimary
  cases hp : p.pending with
  | none =>
    simp only [Scope.install, hp, Scope.publish, Namespace.overlay, Namespace.values, List.lookup_append,
      noPrimary, got]
    simp only [Option.or, and_true]
    simp only [List.map_append, List.mem_append, tags, here, true_or]
  | some entry =>
    obtain ⟨z, a, sig⟩ := entry
    have absent : ((z :: a.toList).map fun u => (u, s.key z)).lookup y = none := by
      apply lookup_miss
      simp only [List.map_map, Function.comp_def, List.map_id']
      simp only [back, hp, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, not_or] at other
      exact other.1.1.1.2
    simp only [Scope.key] at noPrimary got absent tags
    simp only [Scope.install, hp, Scope.specify, Scope.key, Scope.publish, Namespace.overlay, Namespace.values,
      List.lookup_append, absent, noPrimary, got]
    simp only [Option.or, and_true]
    simp only [List.map_append, List.mem_append, tags, here, or_true, true_or]

end Silmaril.Logic.Lem.Elaboration.Proofs
