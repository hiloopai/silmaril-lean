module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Defs
public import Silmaril.Logic.Institution.Room

/-! # An institution of possible bulk replies

A sentence asks whether a given issuer can obtain a particular reply to an
enabled call in some state. This is local possibility, without a choice of
initial states or a claim of reachability.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk

open CategoryTheory Silmaril.Logic.Institution

instance : Category Mask where
  Hom a b := PLift (a ≤ b)
  id _ := ⟨fun _ h => h⟩
  comp f g := ⟨fun k h => g.down k (f.down k h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (I : Interface.{0, 0}) (T E : Type)

def room (m : Mask) : Room.{0, 0, 1} where
  Sen := T × (api m).Cmd × Outcome
  Mod := Cat.of (Model I T E m)
  Sat M φ := ∃ e s u, M.extra φ.1 φ.2.1 φ.2.2 e s u

def corridor {a b : Mask} (h : a ≤ b) : room I T E a ⟶ room I T E b :=
  ⟨fun φ => (φ.1, (widen h).cmdMap φ.2.1, φ.2.2), reduct I T E h, fun _ _ => Iff.rfl⟩

/-- Sentences widen, models restrict, and satisfaction is unchanged. -/
def institution : Mask ⥤ Room.{0, 0, 1} where
  obj := room I T E
  map f := corridor I T E f.down
  map_id _ := rfl
  map_comp _ _ := rfl

end Silmaril.Machine.MemInterface.V2.Sail.Bulk
