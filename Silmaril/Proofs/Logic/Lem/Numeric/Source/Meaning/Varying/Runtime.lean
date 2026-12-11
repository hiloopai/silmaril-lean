module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Equations

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
open Elaboration (World Scope Extension)
open Silmaril.Inst (Institution Comorphism)
universe u z
variable {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
  {T : Core.TypeModel} {w v finish : World} {r : Elaboration.Rules}

private theorem runtime_eq {D : Core.TypeModel} (hd : w.types = D) :
    Development.runtime w = ⟨D, w.runtimeAt hd⟩ := by
  cases hd; rfl

private theorem pull_runtime {D : Core.TypeModel} (hd : w.types = D) (f : Extension w finish) :
    pull (w := w.frame) hd f.hom (finish.runtimeAt (f.types_eq.trans hd)) = w.runtime := by
  cases hd; exact f.runtime_reduct

theorem compiled_runtime_iff {key sig} (out : Whole.Export T v.frame key sig)
    (term : sig.scheme.Body w.frag) (op : Adapter.Operations T w r)
    (step : Extension w v) (tail : Extension v finish)
    (E : Development.Target.EquationCompiler c) (N : B.Mod (c.sig finish.frag))
    (model : c.mod _ N = Development.runtime finish) :
    letI := Vector.types T
    (∀ ν ok, (B.I.obj _).Sat N (equation (w := w.frame) E out term
      op.vec.hom (step.comp tail).hom tail.hom ν ok)) ↔
        out.value v.runtime = sig.scheme.denote (w.runtimeAt op.types) term := by
  let _ := Vector.types T
  let f := step.comp tail
  let M := finish.runtimeAt (f.types_eq.trans op.types)
  have old : pull (w := w.frame) op.types f.hom M = w.runtime := pull_runtime op.types f
  have new : pull out.types tail.hom M = v.runtime := pull_runtime out.types tail
  have vec : M.reduct (op.vec.hom.comp f.hom) = Vector.model T :=
    (congrArg (Core.Model.reduct op.vec.hom) (f.runtimeAt_reduct op.types)).trans op.vec.agrees
  have eqs := compiled_iff (w := w.frame) E out term op.types op.vec.hom f.hom tail.hom N M
    (model.trans (runtime_eq _)) (old.symm ▸ w.dataLaw (by simp [op.policy])) vec
  rw [old, new] at eqs
  exact eqs

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
