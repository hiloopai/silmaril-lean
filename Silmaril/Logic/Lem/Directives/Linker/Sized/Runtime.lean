module

public import Silmaril.Logic.Lem.Directives.Linker.Sized.Thms
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Runtime

/-! # One runtime witness for all selected numeric representation equations -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Sized
open Numeric.Source.Meaning.Varying (equation compiled_runtime_iff)
open Silmaril.Inst (Institution Comorphism)
universe u z

/-- At the actual installation and suffix the final runtime expansion
satisfies every size equation. The model is independent of the site. -/
theorem Definition.runtime_equations {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
    {w v finish : Elaboration.World} {t dst T s path xs e x r}
    (a : Definition t dst T w.frame v.frame s path xs e x)
    (op : Numeric.Adapter.Operations T w r) (step : Elaboration.Extension w v) (tail : Elaboration.Extension v finish)
    (E : Development.Target.EquationCompiler c) (N : B.Mod (c.sig finish.frag))
    (model : c.mod _ N = Development.runtime finish) :
    letI := Numeric.Vector.types T
    ∀ ν ok, (B.I.obj _).Sat N (equation (w := w.frame) E a.output a.body.term
      op.vec.hom (step.comp tail).hom tail.hom ν ok) :=
  letI := Numeric.Vector.types T
  (compiled_runtime_iff a.output a.body.term op step tail E N model).mpr a.realizes.denote

end Silmaril.Logic.Lem.Directives.Linker.Sized
