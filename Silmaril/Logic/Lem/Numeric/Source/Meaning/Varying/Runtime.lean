module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Equations
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Linked
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Runtime

/-! # Simultaneous witnesses for numeric installation equations -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Elaboration (World Scope Extension)
open Silmaril.Inst (Institution Comorphism)
universe u z
variable {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
  {T : Core.TypeModel} {w v finish : World} {s : Scope} {x : String}
  {b : Surface.Binding Surface.Expr} {rhs : Surface.Expr} {r : Elaboration.Rules}

/-- Both sides of an indexed equation refer to the original symbols
through the actual step and suffix, also for a representation job. -/
theorem compiled_runtime_iff {key sig} (out : Whole.Export T v.frame key sig)
    (term : sig.scheme.Body w.frag) (op : Adapter.Operations T w r)
    (step : Extension w v) (tail : Extension v finish)
    (E : Development.Target.EquationCompiler c) (N : B.Mod (c.sig finish.frag))
    (model : c.mod _ N = Development.runtime finish) :
    letI := Vector.types T
    (∀ ν ok, (B.I.obj _).Sat N (equation (w := w.frame) E out term
      op.vec.hom (step.comp tail).hom tail.hom ν ok)) ↔
        out.value v.runtime = sig.scheme.denote (w.runtimeAt op.types) term :=
  Proofs.compiled_runtime_iff out term op step tail E N model

/-- Every admitted equation at every such installation holds in the
same final runtime expansion, for any subsequent lexical extension. -/
theorem Definition.runtime_equations (a : Definition T s x b rhs v.frame w.frame)
    (op : Adapter.Operations T w r) (step : Extension w v) (tail : Extension v finish)
    (E : Development.Target.EquationCompiler c) (N : B.Mod (c.sig finish.frag))
    (model : c.mod _ N = Development.runtime finish) :
    letI := Vector.types T
    ∀ ν ok, (B.I.obj _).Sat N (equation (w := w.frame) E a.binding.output a.term
      op.vec.hom (step.comp tail).hom tail.hom ν ok) :=
  (compiled_runtime_iff a.binding.output a.term op step tail E N model).mpr
    (a.reference.trans (a.agrees w.runtime (w.dataLaw (by simp [op.policy]))
      (fun ν ok => runtime_payloads ν ok a.term)))

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
