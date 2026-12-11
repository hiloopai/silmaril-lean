module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Equations

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
open Elaboration (World Scope Extension)
open Silmaril.Inst (Institution Comorphism)
universe u z
variable {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
  {T : Core.TypeModel} {w v finish : World} {s : Scope} {x : String}
  {b : Surface.Binding Surface.Expr} {rhs : Surface.Expr} {r : Elaboration.Rules}

private theorem runtime_eq {D : Core.TypeModel} (hd : w.types = D) :
    Development.runtime w = ⟨D, w.runtimeAt hd⟩ := by
  cases hd; rfl

private theorem pull_runtime {D : Core.TypeModel} (hd : w.types = D) (f : Extension w finish) :
    pull (w := w.frame) hd f.hom (finish.runtimeAt (f.types_eq.trans hd)) = w.runtime := by
  cases hd; exact f.runtime_reduct

theorem runtime_equations (a : Definition T s x b rhs v.frame w.frame)
    (op : Adapter.Operations T w r) (step : Extension w v) (tail : Extension v finish)
    (E : Development.Target.EquationCompiler c) (N : B.Mod (c.sig finish.frag))
    (model : c.mod _ N = Development.runtime finish) :
    letI := Vector.types T
    ∀ ν ok, (B.I.obj _).Sat N (equation (w := w.frame) E a.binding.output a.term
      op.vec.hom (step.comp tail).hom tail.hom ν ok) := by
  let _ := Vector.types T
  let f := step.comp tail
  let M := finish.runtimeAt (f.types_eq.trans op.types)
  have old : pull a.binding.types f.hom M = w.runtime := pull_runtime op.types f
  have new : pull a.binding.output.types tail.hom M = v.runtime := pull_runtime a.binding.output.types tail
  have vec : M.reduct (op.vec.hom.comp f.hom) = Vector.model T :=
    (congrArg (Core.Model.reduct op.vec.hom) (f.runtimeAt_reduct op.types)).trans op.vec.agrees
  apply (a.equations_iff E op.vec.hom f.hom tail.hom N M
    (model.trans (runtime_eq _)) (old.symm ▸ w.dataLaw (by simp [op.policy])) vec
    (fun ν ok => old.symm ▸ runtime_payloads ν ok a.term)).mpr
  rw [old, new]
  exact a.reference

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
