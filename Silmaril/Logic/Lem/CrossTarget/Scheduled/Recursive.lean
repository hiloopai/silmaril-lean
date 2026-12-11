module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Standard
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.Recursive

/-! # Original recursive class equations at the reduct of the final runtime -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Elaboration
variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key}

/-- Recover the typed source arms and their target equations from the
actual installation. Tail iteration need not terminate on every input. -/
def Origin.Equations (a : Origin d k) (b : Recursion.Source.Binding) : Prop :=
  if (a.site.after.bodyAt k).isSome then
    Recursion.Spine.Ordered.RealizedAt a.site.before a.site.scope [b] a.site.suffix.reductFrame
  else Recursion.Iteration.RealizedAt a.site.before a.site.scope [b] a.site.suffix.reductFrame

/-- The growth of the class log rules out the other recursive rules.
No second lowering, equality test or runtime evaluation is needed. -/
theorem Origin.recursive (a : Origin d k) {ts b}
    (decl : a.site.decl.val = .value (.recursive ts [b])) (key : a.site.scope.key (Recursion.Source.name b) = k)
    (only : Recursion.Source.Governed d.policy (.value (.recursive ts [b]))) :
    a.Equations b := Proofs.recursive a decl key only

theorem governs_collections {D} (lib : Library.Collections.Supply D) {r : Rules} {ts bs}
    (old : Recursion.Source.Governed r (.value (.recursive ts bs)))
    (eq : (Library.Collections.rules lib t).target = r.target) :
    Recursion.Source.Governed ((Library.Collections.rules lib t).union r eq) (.value (.recursive ts bs)) :=
  Proofs.collections lib eq old

theorem governs_unfoldr {r : Rules} {ts b} (ne : Recursion.Source.name b ≠ "unfoldr")
    (old : Recursion.Source.Governed r (.value (.recursive ts [b])))
    (eq : (Library.Lists.Unfoldr.rules t).target = r.target) :
    Recursion.Source.Governed ((Library.Lists.Unfoldr.rules t).union r eq) (.value (.recursive ts [b])) :=
  Proofs.unfoldr ne eq old

end Silmaril.Logic.Lem.CrossTarget.Scheduled
