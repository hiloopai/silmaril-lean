module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ResourceMix.Path

/-! # Satisfaction under the two reducts -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution

open CategoryTheory Silmaril.Logic.Institution

variable {I A B : Interface.{0, 0}} {T E F G : Type}

def extend : room (𝟭 (Extension.Model I T E)) ⟶
    room (realize : Extension.Extended I A T E F ⥤ _) where
  sen := Sentence.map add
  mod := Extension.forget I A T E F
  sat X p := by exact Proofs.transport add (fun a => by cases a <;> rfl) p

def left : room (realize : Extension.Extended I A T E F ⥤ _) ⟶
    room (joint : Model I A B T E F G ⥤ _) where
  sen := Sentence.map add
  mod := keepLeft
  sat X p := (extend.sat (layer.obj X) p)

def right : room (realize : Extension.Extended I B T E G ⥤ _) ⟶
    room (joint : Model I A B T E F G ⥤ _) where
  sen := Sentence.map insert
  mod := keepRight
  sat X p := by exact Proofs.transport insert (Proofs.insert_step X) p

/-- Both the model reduct and sentence translation agree around the square. -/
theorem square :
    (extend ≫ left : room (𝟭 (Extension.Model I T E)) ⟶ room (joint : Model I A B T E F G ⥤ _)) =
      extend ≫ right :=
  Room.hom_ext (funext Proofs.square) rfl

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution
