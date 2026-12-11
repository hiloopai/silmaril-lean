module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Thms
public import Silmaril.Logic.Lem.Standard.Thms

/-! # Checking priority at a Standard inductive declaration -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Comparison
open Elaboration (Scope World Publication Extension)
variable {t : Surface.Target} (p : Standard.Prepared t) {w : World}

theorem included : (Adapter.policy t).Included p.rules := by
  refine (Elaboration.Component.trans ?_ p.sourcePart).rules
  unfold Standard.Prepared.sourceRules
  refine Elaboration.Component.trans ?_ (Elaboration.Component.right ?_) <;>
    first | apply Elaboration.Component.left | rfl

abbrev Prefix := Extension (World.start p.rules p.types) w

/-- Keep the actual recursive expression checker and all competing handlers.
Only the inductive-declaration component abstains. -/
def uncontested (ext : Prefix (w := w) p) (fuel : Nat) (s : Scope) (d : Surface.Decl)
    (pub : Publication) : Bool :=
  let hooks := p.hooks.forward ext
  let go := fun ps => Elaboration.synthGroup w (hooks.runGroup w rfl rfl) s.visible ps fuel
  ((p.adapterWith (fun _ _ => {})).hooks.runInstallKeys w ext.rules_eq ext.types_eq s d pub go).isNone

variable {F : Core.Fragment} {n m} {σ : Signature n m} {B : Block F σ} {f : Core.Hom F w.frag}
  {D} (Q : Adapter.Full D) {s : Scope} {d : Surface.Decl} {pub : Publication}
  (c : Reconstructed t w s d pub f B) (plain : ¬ generates c.batch.group.members)

def Reconstructed.advance (ext : Prefix (w := w) p) : Prefix (w := c.world Q plain) p :=
  ext.comp (c.batch.withFull Q (included p) ext.rules_eq plain).extension

end Silmaril.Logic.Lem.Indreln.Source.Comparison
