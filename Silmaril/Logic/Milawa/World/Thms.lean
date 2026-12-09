module

public import Silmaril.Logic.Milawa.World.Defs
import Silmaril.Proofs.Logic.Milawa.World

public section

namespace Silmaril.Milawa

theorem World.find_first (world : World) (rest : List World) :
    World.find world.index (world :: rest) = some world := by simp [World.find]

theorem World.resolve_iff {ctx : Context} {index : Nat} {worlds : List World} {world : World} :
    World.resolve ctx index worlds = some world ↔
      worldsOk ctx worlds = true ∧ World.find index worlds = some world := by
  by_cases valid : worldsOk ctx worlds = true <;> simp [World.resolve, valid]

theorem World.find_ok {ctx : Context} {worlds : List World} {index : Nat} {world : World}
    (valid : worldsOk ctx worlds = true) (found : World.find index worlds = some world) :
    world.index = index ∧ world.shapeOk = true ∧ world.arityOk ctx = true ∧
      world.envOk ctx = true :=
  World.Proofs.find_ok valid found

end Silmaril.Milawa
