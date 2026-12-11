module

public import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Defs

public section
namespace Silmaril.Logic.Lem.Elaboration.Lexical.Proofs

open Pattern.Expression (namesWith)

private theorem sequences {α} {ps : List α} {f g : α → List String}
    (h : ∀ p ∈ ps, f p ⊆ g p) :
    (ps.map f).reverse.flatten ⊆ (ps.map g).reverse.flatten := by
  intro x hx
  simp only [List.mem_flatten, List.mem_reverse, List.mem_map] at hx ⊢
  obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := hx
  exact ⟨_, ⟨p, hp, rfl⟩, h p hp he⟩

private theorem possible (b : Surface.Name → Bool) (p : Surface.Pattern) :
    namesWith b p ⊆ namesWith (fun _ => true) p := by
  fun_induction namesWith b p
  all_goals rw [namesWith]
  all_goals first | assumption | exact sequences (by assumption) | grind

private theorem raw {d xs} (h : inactiveBindings d = some xs) : xs ⊆ localNames d := by
  unfold localNames
  split
  · cases h
  · rw [h]; exact fun _ m => List.mem_append_left _ m
  · rw [h]; exact fun _ m => m

private theorem patterned {s : Scope} {ts b xs} (h : patternReservations s.visible (headPattern b) = some xs) :
    xs ⊆ localNames (.value (.plain ts b)) := by
  unfold patternReservations at h
  dsimp only at h
  split at h
  · cases h
  · cases Option.some.inj h
    exact fun _ m => List.mem_append_right _ (possible _ _ m)

private theorem plain {s ts b xs} (res : plainReservations s b = some xs) :
    xs ⊆ localNames (.value (.plain ts b)) := by
  unfold plainReservations at res
  split at res
  · split at res
    · cases Option.some.inj res; simp
    · split at res
      · apply raw
        simp only [inactiveBindings, ‹bindingRhs b = _›, Option.map_some]
        exact res
      · exact patterned res
  · exact patterned res

private theorem reserved {s d xs} (res : reservations s d = some xs) : xs ⊆ localNames d := by
  unfold reservations at res
  split at res
  · obtain ⟨ys, h, rfl⟩ := Option.map_eq_some_iff.mp res
    exact fun _ m => raw h (List.mem_filter.mp m).1
  · exact plain res
  · split at res
    · exact raw res
    · cases res
  · exact raw res

private theorem absent {x : String} {xs : List String} (fresh : x ∉ xs) (key : String → Key) :
    (xs.map fun y => (y, key y)).lookup x = none := by
  apply List.lookup_eq_none_iff.mpr
  intro b hb
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact bne_iff_ne.mpr (fun eq => fresh (eq ▸ hy))

private theorem ordinary_absent {k d vs x} (h : Ordinary k d vs) (fresh : x ∉ localNames d) :
    vs.lookup x = none := by
  cases h with
  | spec => exact absent fresh _
  | value rhs =>
    simp only [localNames, inactiveBindings, rhs, Option.map_some, Option.getD_some] at fresh
    exact absent (fun h => fresh (List.mem_append_left _ h)) (fun y => k ++ [y])

theorem check_private {path ds jobs x t sites} (ok : checkPrivate path ds jobs x = true) :
    Private (Offered t jobs sites) path ds x := by
  simp only [checkPrivate, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ok
  intro d hd
  obtain ⟨off, fresh⟩ := ok.1 d hd
  have fresh : x ∉ localNames d.val := by simpa using fresh
  refine ⟨off, ?_⟩
  intro vs h
  cases d
  cases h with
  | ordinary _ src => exact ordinary_absent src fresh
  | install mem => simpa using ok.2 _ mem
  | inactive _ res _ =>
    apply absent
    exact fun hx => fresh (reserved res (List.mem_reverse.mp hx))

end Silmaril.Logic.Lem.Elaboration.Lexical.Proofs
