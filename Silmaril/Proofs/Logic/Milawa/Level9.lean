module

public import Silmaril.Logic.Milawa.Level9.Defs

public section

namespace Silmaril.Milawa.Level9.Proofs

universe u v w x

variable {Index : Type u} {World : Type v} {Theory : Type w} {Term : Type x}

theorem selected_world_mem [DecidableEq Index] (request : UrewriteRequest Index Theory Term)
    (indexOf : World → Index) {worlds : List World} {world : World} {theory : Theory}
    (resolved : request.resolve indexOf worlds = some (world, theory)) :
    world ∈ worlds ∧ indexOf world = request.worldIndex ∧ theory = request.theory := by
  simp only [UrewriteRequest.resolve, Option.map_eq_some_iff, Prod.mk.injEq] at resolved
  obtain ⟨selected, found, rfl, rfl⟩ := resolved
  change worlds.find? (fun w => decide (indexOf w = request.worldIndex)) = some selected at found
  have matched := List.find?_some found
  exact ⟨List.mem_of_find?_eq_some found, of_decide_eq_true matched, rfl⟩

end Silmaril.Milawa.Level9.Proofs
