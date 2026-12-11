module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Recover type-only declarations from a successful standard source link -/

namespace Silmaril.Logic.Lem.Library.Transform.Proofs
open Elaboration
variable {t : Surface.Target} {ss : Sources} {d : Standard.Linked t ss}

public theorem unavailable {q rr profile} {s : Scope} {decl : Surface.Decl} {x : String} {sig : Signature}
    (ok : Standard.linkSources t ss q rr profile = .ok d)
    (job : Job.install s decl (Unavailable.specPub x none sig) ∈ d.development.files.jobs) :
    ∃ n ty, decl.val = .spec n none ty ∧ n.val = x ∧ SpecifiesIn s.visible ty sig ∧
      InSources d.source.inputs s.path decl.val ∧ (s.key x, sig) ∈ d.development.exports.unavailable ∧
      ∀ w, Extension w d.development.world → w.lookup (s.key x) = none ∧ w.familyAt (s.key x) = none := by
  obtain ⟨n, ty, form, name, typed, _, mem⟩ := d.development.unavailableSpec job rfl
  exact ⟨n, ty, form, name, typed, (d.development.install_origin job).1, mem,
    fun _ h => d.development.noImplementation (Standard.linkSources_separated ok) mem h⟩

end Silmaril.Logic.Lem.Library.Transform.Proofs
