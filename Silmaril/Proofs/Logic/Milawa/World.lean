module

public import Silmaril.Logic.Milawa.World.Defs

public section

namespace Silmaril.Milawa.World.Proofs

theorem find_ok {ctx : Context} {worlds : List World} {index : Nat} {world : World}
    (valid : worldsOk ctx worlds = true) (found : World.find index worlds = some world) :
    world.index = index ∧ world.shapeOk = true ∧ world.arityOk ctx = true ∧
      world.envOk ctx = true := by
  unfold World.find at found
  have indexMatches := List.find?_some found
  have checks := List.all_eq_true.mp valid world (List.mem_of_find?_eq_some found)
  simpa only [World.valid, beq_iff_eq, Bool.and_eq_true, and_assoc] using And.intro indexMatches checks

end Silmaril.Milawa.World.Proofs
