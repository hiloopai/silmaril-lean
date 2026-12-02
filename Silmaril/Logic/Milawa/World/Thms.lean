module

public import Silmaril.Logic.Milawa.World.Defs

public section

namespace Silmaril.Milawa

theorem World.find_first (world : World) (rest : List World) :
    World.find world.index (world :: rest) = some world := by simp [World.find]

theorem World.resolve_iff {ctx : Context} {index : Nat} {worlds : List World} {world : World} :
    World.resolve ctx index worlds = some world ↔
      worlds.all (World.valid ctx) = true ∧ World.find index worlds = some world := by
  by_cases valid : worlds.all (World.valid ctx) = true <;> simp [World.resolve, valid]

end Silmaril.Milawa
