module

public import Silmaril.Logic.Lem.Library.Transform.Specifications.Defs
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

import all Silmaril.Logic.Lem.Library.Transform.Specifications.Defs
import Silmaril.Proofs.Logic.Lem.Library.Transform.Unavailable

/-! # Recover type-only declarations from a successful standard source link -/

public section
namespace Silmaril.Logic.Lem.Library.Transform
open Elaboration
variable {t : Surface.Target} {ss : Sources} {d : Standard.Linked t ss}

/-- Every type-only installation has its original source signature. Neither runtime
table contains its canonical key, even before the end of the link. Applies in
particular to all eight Transform specifications from `unavailable?`. -/
theorem unavailable {q rr profile} {s : Scope} {decl : Surface.Decl} {x : String} {sig : Signature}
    (ok : Standard.linkSources t ss q rr profile = .ok d)
    (job : Job.install s decl (Unavailable.specPub x none sig) ∈ d.development.files.jobs) :
    ∃ n ty, decl.val = .spec n none ty ∧ n.val = x ∧ SpecifiesIn s.visible ty sig ∧
      InSources d.source.inputs s.path decl.val ∧ (s.key x, sig) ∈ d.development.exports.unavailable ∧
      ∀ w, Extension w d.development.world → w.lookup (s.key x) = none ∧ w.familyAt (s.key x) = none :=
  Proofs.unavailable ok job

namespace Specifications
open Shallow
set_option maxRecDepth 40000

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

/-- All eight source declarations, at their exact signatures, on each prover selection. -/
theorem published : (linked t on).development.exports.unavailable = signatures.reverse := by
  rcases on with rfl | rfl <;> lem_rfl

/-- Take the identity extension to rule out both forms of implementation in the final world. -/
theorem absent {w : World} {k : Key} {sig : Signature}
    (h : (k, sig) ∈ signatures) (prior : Extension w (linked t on).development.world) :
    w.lookup k = none ∧ w.familyAt k = none := by
  have mem : (k, sig) ∈ (linked t on).development.exports.unavailable := by
    rw [published, List.mem_reverse]; exact h
  exact (linked t on).development.noImplementation (Standard.linkSources_separated (linked_ok t on)) mem prior

end Specifications
end Silmaril.Logic.Lem.Library.Transform
