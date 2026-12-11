module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Calls
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms

/-! # Admitted family references inside ordered cases and vector expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Elaboration (Namespace Rules DevelopmentWith)
open Reconstruction.Expression
variable {r : Rules} {D T : Core.TypeModel} {fs : List Surface.File} {b : DevelopmentWith r D fs}
  (i : Read.Mixed.Inputs b T) (ps : List String) (ns : Namespace)

def clients : Forms ps := (Read.Mixed.forms i ps ns).sum (Instances (Instances.present b.world.frame) ns ps)

def code : Handler (clients i ps ns) (Site.Code b.world.frag) :=
  Handler.sum (Read.Mixed.code i ps ns) Instances.code

def ready : Condition (clients i ps ns) b.world.frag :=
  Condition.sum (Read.Mixed.ready i ps ns) (Instances.ready b.world ns)

/-- Combine at each node, including every pattern arm and vector element. -/
def withFamilies (fuel := 256) (pick : Instances.Sizes b.world := Instances.inferSizes _) :
    Read.Proposer b.world (code i ps ns) (ready i ps ns) :=
  (Read.Mixed.proposer i ps ns fuel).sum (Instances.proposer b.world ns pick)

theorem licensed (c : Adapter.Calls b.world r) : Licensed b.world ns (code i ps ns) (ready i ps ns) :=
  Licensed.sum (Read.Mixed.licensed i ns) (Instances.licensed c (Instances.ready b.world ns))

noncomputable def meaning (δ : Core.TyEnv ps.length) : Handler (clients i ps ns) (@Site.Value ps D δ) :=
  letI := D
  let M := b.world.runtimeAt b.files.extension.types_eq
  Handler.sum (Read.Mixed.meaning i ns δ) (Instances.value (Instances.interpretation (w := b.world.frame) M) δ)

theorem realizes (δ : Core.TyEnv ps.length) :
    letI := D
    Realizes (b.world.runtimeAt b.files.extension.types_eq) δ (code i ps ns) (ready i ps ns) (meaning i ps ns δ) :=
  letI := D
  Realizes.sum (Read.Mixed.realizes i ns δ)
    (Instances.realizes (w := b.world.frame) (b.world.runtimeAt b.files.extension.types_eq) δ (Instances.ready b.world ns))

end Silmaril.Logic.Lem.Numeric.Source.Meaning
