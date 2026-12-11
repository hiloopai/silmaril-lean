module

public import Silmaril.Logic.Lem.Numeric.Shallow.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Shallow.Targets

/-! # All admitted equations in one target interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Scheme
open Core (Hom Fragment Definitions Interpretation Model)
open Development.Target (EquationCompiler)
open Indreln.Binders (global)
universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
    {n k} (s : Scheme n k) (E : EquationCompiler c) {F : Fragment} (f g : Hom s.fragment F)
    (X : B.Mod (c.sig F))

/-- Use any checked equation compiler. The right-hand definitions
may use any target-fragment slots, including a solved prefix. -/
theorem equations_iff (ds : Definitions F s.fragment) :
    let M := c.mod _ X
    letI := M.types
    (∀ ν ok, (B.I.obj _).Sat X (E.emit (global (f _ (.mk ν ok))) (ds _ (.mk ν ok)))) ↔
      M.terms.reduct f = ds.model M.terms := by
  refine Iff.trans ?_ ((Proofs.equations s f ds (c.mod _ X).terms).trans (s.valuesEquiv _).injective.eq_iff)
  exact forall_congr' fun _ => forall_congr' fun _ => (E.sat X _ _).trans (Lem.ToHOL.equation_holds_iff _ _ _)

/-- Emit an equation between the two symbols at the same admitted
assignment. Even identical erased schemes can denote distinct widths. -/
def comparison (ν : Assignment k) (ok : Satisfies s.ranges ν) : B.Sen (c.sig F) :=
  E.emit (global (Γ := Fin.elim0) (f _ (.mk ν ok))) (global (g _ (.mk ν ok)))

private theorem rename_model {F G : Fragment} (g : Hom G F) (M : Interpretation F) :
    letI := M.types
    Definitions.model (fun _ a => global (g _ a)) M.terms = M.terms.reduct g := by
  let _ := M.types
  funext t a δ
  exact eq_of_heq ((Core.Ref.mk t (g t a) Core.Ty.param).eval_term t.body.subst_id M.terms δ (fun j => j.elim0))

/-- The comparison observes all type assignments of this particular slot. -/
theorem comparison_at_iff (ν : Assignment k) (ok : Satisfies s.ranges ν) :
    let M := c.mod _ X
    (B.I.obj _).Sat X (s.comparison E f g ν ok) ↔
      (M.reduct f).terms _ (.mk ν ok) = (M.reduct g).terms _ (.mk ν ok) := by
  let _ := (c.mod _ X).types
  refine ((E.sat X _ _).trans (Development.body_equation_iff _ _ _)).trans (funext_iff.symm.trans ?_)
  exact iff_of_eq (congrArg (Eq _) (congrFun (congrFun (rename_model g (c.mod _ X)) _) (.mk ν ok)))

/-- Equality of the entire tables amounts to truth of every equation
in this schema. The schema may be infinite. -/
theorem comparison_iff :
    (∀ ν ok, (B.I.obj _).Sat X (s.comparison E f g ν ok)) ↔
      (c.mod _ X).reduct f = (c.mod _ X).reduct g := by
  refine (s.equations_iff E f X (fun _ a => global (g _ a))).trans ?_
  erw [rename_model g (c.mod _ X)]
  exact ⟨congrArg (Interpretation.mk _), fun h => eq_of_heq (Interpretation.mk.inj h).2⟩

end Silmaril.Logic.Lem.Numeric.Scheme
