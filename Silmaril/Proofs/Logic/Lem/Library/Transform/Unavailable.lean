module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Recover type-only declarations from a successful standard source link -/

namespace Silmaril.Logic.Lem.Library.Transform.Proofs
open Elaboration
variable {t : Surface.Target} {ss : Sources} {d : Standard.Linked t ss}

private theorem separated (ok : Standard.linkSources t ss = .ok d) : d.development.separated := by
  unfold Standard.linkSources at ok
  split at ok
  · cases ok
  · rename_i fs _
    unfold Standard.linkFiles at ok
    cases h : Standard.prepare t fs with
    | error => rw [h] at ok; cases ok
    | ok p =>
      rw [h] at ok
      simp only [bind, Except.bind] at ok
      cases h' : linkFilesWith p.rules p.types p.hooks fs with
      | error => rw [h'] at ok; cases ok
      | ok b =>
        rw [h'] at ok
        cases Except.ok.inj ok
        exact linkAfter_separated h'

public theorem unavailable {s : Scope} {decl : Surface.Decl} {x : String} {sig : Signature}
    (ok : Standard.linkSources t ss = .ok d)
    (job : Job.install s decl (Unavailable.specPub x none sig) ∈ d.development.files.jobs) :
    ∃ n ty, decl.val = .spec n none ty ∧ n.val = x ∧ SpecifiesIn s.visible ty sig ∧
      InSources d.source.inputs s.path decl.val ∧ (s.key x, sig) ∈ d.development.exports.unavailable ∧
      ∀ w, Extension w d.development.world → w.lookup (s.key x) = none ∧ w.familyAt (s.key x) = none := by
  obtain ⟨n, ty, form, name, typed, _, mem⟩ := d.development.unavailableSpec job rfl
  exact ⟨n, ty, form, name, typed, (d.development.install_origin job).1, mem,
    fun _ h => d.development.noImplementation (separated ok) mem h⟩

end Silmaril.Logic.Lem.Library.Transform.Proofs
