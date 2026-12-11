module

public import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Defs

public section
namespace Silmaril.Logic.Lem.Elaboration.Lexical.Proofs

private theorem raw {d xs} (h : inactiveBindings d = some xs) : xs = localNames d := by
  unfold localNames
  split
  · cases h
  · rw [h]; rfl

private theorem reserved {s d xs} (res : reservations s d = some xs) : xs ⊆ localNames d := by
  unfold reservations at res
  split at res
  · obtain ⟨ys, h, rfl⟩ := Option.map_eq_some_iff.mp res
    rw [← raw h]
    exact fun _ m => (List.mem_filter.mp m).1
  · obtain ⟨ys, h, rfl⟩ := Option.map_eq_some_iff.mp res
    rw [← raw h]
    exact fun _ m => (List.mem_filter.mp m).1
  · rw [raw res]; exact fun _ m => m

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
    exact absent fresh (fun y => k ++ [y])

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
