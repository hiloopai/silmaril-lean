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

/-- Every admitted equation at every such installation holds in the
same final runtime expansion, for any subsequent lexical extension. -/
theorem Definition.runtime_equations (a : Definition T s x b rhs v.frame w.frame)
    (op : Adapter.Operations T w r) (step : Extension w v) (tail : Extension v finish)
    (E : Development.Target.EquationCompiler c) (N : B.Mod (c.sig finish.frag))
    (model : c.mod _ N = Development.runtime finish) :
    letI := Vector.types T
    ∀ ν ok, (B.I.obj _).Sat N (equation (w := w.frame) E a.binding.output a.term
      op.vec.hom (step.comp tail).hom tail.hom ν ok) :=
  Proofs.runtime_equations a op step tail E N model

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
