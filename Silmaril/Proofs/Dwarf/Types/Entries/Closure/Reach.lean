module

public import Silmaril.Dwarf.Types.Entries.Closure.Reach
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Types.Entries.Closure

open Silmaril.Dwarf Silmaril.Dwarf.Types.Entries.Closure
open Info (Catalog Target)

variable {cat : Catalog} {roots : List Target} {d x : Target}

theorem linked : x ∈ links cat d ↔ Edge cat d x := by
  simp only [links, Edge, List.mem_filterMap, referent?, bind, Option.bind_eq_some_iff,
    ← Info.resolve_iff]
  have cv (v : Except Info.Error Target) : v.toOption = some x ↔ v = .ok x := by
    cases v <;> simp [Except.toOption]
  simp only [cv]; grind

theorem destination (h : Edge cat d x) : x ∈ catalogEntries cat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hu, hd⟩ := h
  unfold Info.Selected at hu hd
  have hu' := (List.mem_filter.mp (hu.symm ▸ List.mem_singleton_self x.owner)).1
  have hd' := (List.mem_filter.mp (hd.symm ▸ List.mem_singleton_self x.die)).1
  exact List.mem_flatMap.mpr ⟨x.owner, hu', List.mem_map.mpr ⟨x.die, hd', rfl⟩⟩

theorem expansion (fuel : Nat) (pool active : List Target) (bound : pool.length ≤ fuel)
    (ha : ∀ z ∈ active, Reach cat roots z) :
    let out := expand cat fuel pool active
    (∀ z ∈ out, Reach cat roots z) ∧ (∀ z ∈ active, z ∈ pool → z ∈ out) ∧
    (∀ z ∈ out, ∀ y ∈ links cat z, y ∈ pool → y ∈ out) := by
  induction fuel generalizing pool active with
  | zero =>
    have : pool = [] := List.length_eq_zero_iff.mp (by omega)
    simp [expand, this]
  | succ n ih =>
    dsimp only [expand]
    cases he : active.find? (fun x => decide (x ∈ pool)) with
    | none =>
      have := List.find?_eq_none.mp he
      simpa using this
    | some d =>
      have hd := ha d (List.mem_of_find?_eq_some he)
      have hp : d ∈ pool := by simpa using List.find?_some he
      have hn : (pool.erase d).length ≤ n := by rw [List.length_erase_of_mem hp]; omega
      have hh : ∀ z ∈ links cat d ++ active, Reach cat roots z := by
        intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact .step hd (linked.mp h)
        · exact ha z h
      obtain ⟨hs, hr, hc⟩ := ih _ _ hn hh
      have part : ∀ y ∈ pool, y = d ∨ y ∈ pool.erase d := by
        intro y hy
        simpa using (List.perm_cons_erase hp).mem_iff.mp hy
      simp only [List.mem_cons]
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases hz with rfl | hz
        · exact hd
        · exact hs z hz
      · intro z hz hpz
        exact (part z hpz).imp_right (hr z (List.mem_append.mpr (.inr hz)))
      · intro z hz y hy hpy
        rcases part y hpy with h | h
        · exact .inl h
        right
        rcases hz with rfl | hz
        · exact hr y (List.mem_append.mpr (.inl hy)) h
        · exact hc z hz y hy h

theorem discovery (hr : ∀ z ∈ roots, z ∈ catalogEntries cat) :
    d ∈ discover cat roots ↔ Reach cat roots d := by
  obtain ⟨hs, hi, hc⟩ := expansion (cat := cat) _ (catalogEntries cat) roots (Nat.le_refl _)
    (fun _ h => Reach.root h)
  refine ⟨hs d, fun h => ?_⟩
  induction h with
  | root h => exact hi _ h (hr _ h)
  | step _ e ih => exact hc _ ih _ (linked.mpr e) (destination e)

end Silmaril.Proofs.Dwarf.Types.Entries.Closure
