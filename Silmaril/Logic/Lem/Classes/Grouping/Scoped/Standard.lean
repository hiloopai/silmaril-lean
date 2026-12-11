module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms

/-! # Checking a public Lem definition with scoped, indexed class calls -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped
open Core Lem.Reconstruction Lem.Reconstruction.Expression
open Read.Combined (context runtime constructors)
variable {target : Surface.Target} {ss : Elaboration.Sources}
    (d : Standard.Linked target ss) (path : Elaboration.Key) (sig : Elaboration.Signature)

abbrev Certificate :=
  Shape.Definition d.development path sig
    (forms := fun ns => Form d.development.world (context d ns) ns sig.params)
    (fun _ => code) (fun _ => ready) (fun _ => rule)

/-- Hints see the public class types. The checks of ordinary references
and the emitted head still use the actual linked symbols. -/
def public? (fuel := 128) : Option (Certificate d path sig) :=
  let w := d.development.world
  Shape.definition? d.development path sig _ _ _
    (fun ns => Shape.hint (Link.view w ((context d ns).names w)) ns sig.params fuel)
    (fun ns => proposer w (context d ns) ns fuel) (fun _ => plan) fuel

variable {d path sig}

theorem Certificate.typed (u : Certificate d path sig) :
    let w := d.development.world
    let ns := u.saved.ns
    Shape.Typed (registered w.lookup) (Elaboration.Shape.sourceScheme w ns) ns sig.params
      (rule (w := w) (ctx := context d ns) (ns := ns)) [] Fin.elim0 (.empty _) u.saved.rhs.val u.key :=
  u.tracks.typing

theorem Certificate.lowers (u : Certificate d path sig) :
    Elaboration.Lowers d.development.world u.saved.ns sig.params [] Fin.elim0 u.saved.rhs.val
      sig.result (u.saved.value.saved u.saved.available).erase :=
  u.saved.result.lowers (licensed d.prepared.classes d.development.files.extension.rules_eq rfl)

def Certificate.denote (u : Certificate d path sig) (θ : TyEnv sig.params.length) :
    @Val _ d.prepared.types θ sig.result :=
  letI := d.prepared.types
  u.saved.result.tree.denote (runtime d) θ (meaning (runtime d) θ) (fun i => i.elim0)

theorem Certificate.denotes (u : Certificate d path sig) (θ : TyEnv sig.params.length) :
    u.saved.value.apply θ = u.denote θ :=
  u.saved.denotes θ (meaning (runtime d) θ) (constructors d).1 (constructors d).2
    (realizes (runtime d) θ (constructors d).1)

end Silmaril.Logic.Lem.Classes.Grouping.Scoped
