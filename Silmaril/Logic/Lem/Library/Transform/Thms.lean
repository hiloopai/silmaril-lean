module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

import Silmaril.Proofs.Logic.Lem.Library.Transform.Unavailable

/-! # Recover type-only declarations from a successful standard source link -/

public section
namespace Silmaril.Logic.Lem.Library.Transform
open Elaboration
variable {t : Surface.Target} {ss : Sources} {d : Standard.Linked t ss}

/-- Every type-only installation has its original source signature. Neither runtime
table contains its canonical key, even before the end of the link. Applies in
particular to all eight Transform specifications from `unavailable?`. -/
theorem unavailable {s : Scope} {decl : Surface.Decl} {x : String} {sig : Signature}
    (ok : Standard.linkSources t ss = .ok d)
    (job : Job.install s decl (Unavailable.specPub x none sig) ∈ d.development.files.jobs) :
    ∃ n ty, decl.val = .spec n none ty ∧ n.val = x ∧ SpecifiesIn s.visible ty sig ∧
      InSources d.source.inputs s.path decl.val ∧ (s.key x, sig) ∈ d.development.exports.unavailable ∧
      ∀ w, Extension w d.development.world → w.lookup (s.key x) = none ∧ w.familyAt (s.key x) = none :=
  Proofs.unavailable ok job

end Silmaril.Logic.Lem.Library.Transform
