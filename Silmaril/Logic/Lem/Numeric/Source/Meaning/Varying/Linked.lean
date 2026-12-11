module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Bindings
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Linked

/-! # Recover the varying-model certificate from a checked numeric installation -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Elaboration (Scope World Publication Job CheckedInstallation Extension bindingRhs)
variable {s : Scope} {l : Surface.Span} {ts : Surface.Targets} {b : Surface.Binding Surface.Expr}
  {x : Surface.Name} {rhs : Surface.Expr} {p : Publication} {t : Surface.Target}

theorem authorized {w v : World} (a : Standard.Prepared t) (hr : w.rules = some a.rules)
    (h : Reconstruction.Authorized w v s ⟨l, .value (.plain ts b)⟩ p)
    (site : p.families ≠ []) (eq : bindingRhs b = some (x, rhs)) :
    Nonempty (Definition a.types s x.val b rhs v.frame w.frame) :=
  Proofs.authorized a hr h site eq

/-- No export lookup in the final namespace is needed. The through
and suffix maps carry the original symbols into the final signature. -/
theorem linked {ss} (a : Standard.Linked t ss)
    (job : Job.install s ⟨l, .value (.plain ts b)⟩ p ∈ a.development.files.jobs)
    (site : p.families ≠ []) (eq : bindingRhs b = some (x, rhs)) :
    ∃ (w : World) (i : CheckedInstallation w s ⟨l, .value (.plain ts b)⟩ p)
      (_ : Extension i.world a.development.world),
        Nonempty (Definition a.prepared.types s x.val b rhs i.world.frame w.frame) := by
  obtain ⟨w, i, tail, _⟩ := a.development.installed job
  have hr := (i.extension.comp tail).rules_eq.symm.trans a.development.files.extension.rules_eq
  exact ⟨w, i, tail, authorized a.prepared hr i.justified site eq⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
