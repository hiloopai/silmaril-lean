module

public import Silmaril.Logic.Lem.Directives.Family.Adapter
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms

/-! # Checking a family at its actual place in a linked development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family
open Core
open Elaboration (Build World Extension)
open CrossTarget.Scheduled (Site sites)

variable {w z : World} {t : Surface.Target}

/-- The job already records the scope, source span and preceding frame.
This check is also available when a different adapter scheduled the job. -/
def checkSite (t : Surface.Target) (a : Site z) :
    Elaboration.Check (Checked t a.before.lookup a.scope.visible a.decl.val) :=
  check a.before.lookup a.scope.visible t a.decl.span a.decl.val

theorem scheduled {reg fs} (b : Build t reg w fs) {a : Site b.world} (mem : a ∈ sites b.files) :
    Elaboration.InSources fs a.scope.path a.decl.val ∧ Elaboration.active t a.decl.val :=
  ⟨(b.install_origin (Site.job_mem mem)).1, (b.install_origin (Site.job_mem mem)).2.1⟩

/-- Every installation under the standalone checker records a typed
family. Combined policies can validate the particular site with `checkSite`. -/
theorem installed (a : Site z) (h : a.before.rules = some (rules t)) :
    Nonempty (Checked t a.before.lookup a.scope.visible a.decl.val) ∧ a.pub = {} ∧
      a.after.frame = a.before.frame :=
  a.install.direct h (fun _ f => f)

/-- A constructor or eliminator still names the same operation after
subsequent imports, installations, and definition jobs. -/
theorem Operation.lookup_after {ns p n} (o : Operation w.lookup ns p n) (f : Extension w z) :
    z.lookup o.key = some ⟨o.ref.scheme, f.hom _ o.ref.sym⟩ :=
  f.lookup o.found

end Silmaril.Logic.Lem.Directives.Family
