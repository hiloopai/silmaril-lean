module

public import Silmaril.Logic.Lem.Library.Word.Configuration.Standard
public import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
import all Init.Data.Repr

/-! # The same three-width cast client under the complete Standard policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed
open Elaboration

noncomputable def selected : Configuration := ⟨dimindex, [7,8,16], by decide +kernel⟩
noncomputable def options (t : Surface.Target) : Standard.Profile t := {words? := some selected}

def sources : Sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) client

def external (sign : Bool) : Symbol :=
  .sized (if sign then .signExtend else .zeroExtend)

/-- Both primitives have their specified values at every type assignment.
All four client functions resolve at their indicated types. -/
def Installed {t} (d : Standard.Linked t sources) : Prop :=
  ∀ sign, (external sign).Realized d.prepared.backend selected.profile d.prepared.types
    d.development.world.frame ∧
    ∀ wide, (Shallow.value? d.development ["Client", name wide sign] (scheme wide)).isSome

end Silmaril.Logic.Lem.Library.Word.Mixed
