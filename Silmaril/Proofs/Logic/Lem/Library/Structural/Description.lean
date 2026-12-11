module

public import Silmaril.Logic.Lem.Library.Structural.Logical
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Library.Structural.Description.Proofs
open Core Elaboration

private theorem transport (v : World) {old D} (hd : v.types = D) (h : (Maybe.group old).Realizes D)
    (c : v.frag.Const descriptionScheme) (lookup : v.lookup key = some ⟨_, c⟩)
    (eq : v.runtimeAt hd _ c = meaning h) : RealizedAt v.frame old := by
  cases hd
  exact ⟨h, c, lookup, eq⟩

theorem afterAt {w v : World} {old} (f : Extension w v) (r : RealizedAt w.frame old) : RealizedAt v.frame old := by
  obtain ⟨h, c, k, ec⟩ := r
  exact transport v f.types_eq h (f.hom _ c) (f.lookup k)
    ((congrFun (congrFun f.runtime_reduct descriptionScheme) c).trans ec)

theorem after {w v : World} (f : Extension w v) (r : Realized w.frame) : Realized v.frame := by
  obtain ⟨old, eq⟩ := r
  exact ⟨old, afterAt f eq⟩

theorem installed {r D inputs s d} (b : DevelopmentWith r D inputs)
    (only : ∀ w v, (r.declaration w s d publication v ∨ ∃ cs, r.declarationStep w s d publication v cs) →
      (rules r.target).declaration w s d publication v)
    (job : Job.install s d publication ∈ b.files.jobs) : Specifies s d.val ∧ Realized b.world.frame := by
  obtain ⟨w, i, tail, _⟩ := b.installed job
  have hr : w.rules = some r := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨_, reg, h⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  obtain ⟨_, spec, _, _, result⟩ := only _ _ (h.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩)
  exact ⟨spec, after tail result⟩

end Silmaril.Logic.Lem.Library.Structural.Description.Proofs
