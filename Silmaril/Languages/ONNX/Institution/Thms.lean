module

public import Silmaril.Languages.ONNX.Institution.Defs

@[expose] public section

namespace Silmaril.Languages.ONNX

open CategoryTheory Silmaril.Formats.ONNX Silmaril.Logic.Algebraic

variable {p q r : Signature}

/-- Evaluation of the translated expression agrees with evaluation in the reduct. -/
theorem eval_translateExpr (f : p ⟶ q) (m : Interpretation q) {k : Nat}
    {context : Fin k → TensorDesc} {sort : TensorDesc}
    (v : ∀ i, m.carrier (context i)) (e : Expr p context sort) :
    m.eval v (translateExpr f e) = (reduct f m).eval v e :=
  ManySorted.Signature.Hom.eval_map f.hom m v e

/-- Satisfaction commutes with forward sentence translation and backward model reduct. -/
theorem satisfaction (f : p ⟶ q) (m : Interpretation q) (e : Sentence p) :
    Satisfies m (translate f e) ↔ Satisfies (reduct f m) e :=
  ManySorted.Equation.satisfaction f.hom m e

@[simp] theorem translateExpr_id {k : Nat} {context : Fin k → TensorDesc} {sort : TensorDesc}
    (e : Expr p context sort) : translateExpr (𝟙 p) e = e :=
  ManySorted.Term.map_id e

@[simp] theorem translateExpr_comp (f : p ⟶ q) (g : q ⟶ r) {k : Nat}
    {context : Fin k → TensorDesc} {sort : TensorDesc} (e : Expr p context sort) :
    translateExpr (f ≫ g) e = translateExpr g (translateExpr f e) :=
  ManySorted.Term.map_comp f.hom g.hom e

@[simp] theorem translate_id (e : Sentence p) : translate (𝟙 p) e = e :=
  ManySorted.Equation.map_id e

@[simp] theorem translate_comp (f : p ⟶ q) (g : q ⟶ r) (e : Sentence p) :
    translate (f ≫ g) e = translate g (translate f e) :=
  ManySorted.Equation.map_comp f.hom g.hom e

@[simp] theorem reduct_id (m : Interpretation p) : reduct (𝟙 p) m = m :=
  ManySorted.Signature.Hom.reduct_id m

@[simp] theorem reduct_comp (f : p ⟶ q) (g : q ⟶ r) (m : Interpretation r) :
    reduct (f ≫ g) m = reduct f (reduct g m) :=
  ManySorted.Signature.Hom.reduct_comp f.hom g.hom m

end Silmaril.Languages.ONNX
