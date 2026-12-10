module

public import Silmaril.Logic.Lem.Numeric.Adapter.Thms
public import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Logic.Lem.Resolution.Thms

/-! # Explicit family imports through the default Lem source linker -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (Job publicNames components)
open Constrained (site marked)

variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss) {path : Surface.Path}
  {sizes : List Nat} {args : List (Core.Ty 0)} {a : Core.Ty 0}

/-- At a public family key, ordinary specialization checks the exact
profile and excludes both forms of qualified-family metadata. Its
dictionary guard follows the canonical key through all aliases. -/
theorem standard_specialize_at {k f} (key : (publicNames d.development.exports).Resolves (components path) k)
    (found : d.development.world.familyAt k = some f) :
    let i := site d.prepared.classes d.prepared.qualifiedPart (w := d.development.world)
      d.development.files.extension.rules_eq
    (∃ u, d.specialize path sizes args a = .ok u) ↔
      i.table.lookup k = none ∧ marked (publicNames d.development.exports) k = false ∧
        InstanceType f.profile sizes args a := by
  simp only [Standard.Linked.specialize, key.resolve, bind, Except.bind, Bool.or_eq_true]
  split <;> simp only [Elaboration.reject, reduceCtorEq, exists_false, Option.isSome_iff_ne_none,
    specialize_at d.prepared.includesNumeric d.development key found] at * <;> grind only

/-- A linked registration fixes the profile even when the import uses
a different spelling or the original type names have since been shadowed. -/
theorem standard_specialize_pending {s decl pub x ascii sig}
    (job : Job.install s decl pub ∈ d.development.files.jobs)
    (pending : pub.pendingFamily = some (x, ascii, sig))
    (key : (publicNames d.development.exports).Resolves (components path) (s.key x)) :
    let i := site d.prepared.classes d.prepared.qualifiedPart (w := d.development.world)
      d.development.files.extension.rules_eq
    (∃ u, d.specialize path sizes args a = .ok u) ↔
      i.table.lookup (s.key x) = none ∧ marked (publicNames d.development.exports) (s.key x) = false ∧
        InstanceType sig.profile sizes args a := by
  obtain ⟨_, found, eq⟩ := d.development.pendingFamily job pending
  rw [eq]
  exact standard_specialize_at d key found

end Silmaril.Logic.Lem.Numeric.Adapter
