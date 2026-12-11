module

public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Defs
public import Silmaril.Logic.Lem.Indreln.Positive.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Compilation

/-! # The full predicate interpretation computes the least monotone model -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Compile

open Core Binders
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  (M : Model F) (δ : TyEnv n) (rs : List (Clause F σ))

theorem eval_clausesAt {I : Telescope n} (ds : Env δ I.types) (cs : List (Clause F σ I))
    (ps : Env δ (predicateTypes σ)) :
    (clauses cs).eval (Indreln.Compile.model M) δ (extend ps ds) = true ↔ ClosedAt M δ ds cs (relations ps) :=
  Proofs.eval_clausesAt M δ ds cs ps

/-- Exact even for candidate-dependent heads and higher-order uses
of candidates. Testing closedness does not require monotonicity. -/
theorem eval_clauses (ps : Env δ (predicateTypes σ)) :
    (clauses rs).eval (Indreln.Compile.model M) δ ps = true ↔ Closed M δ rs (relations ps) :=
  Proofs.eval_clauses M δ rs ps

variable (h : Monotone (consequences M δ rs)) (i : Fin m)

theorem eval_declaration (xs : Args T σ δ i) :
    applyPred (σ i).types ((declaration rs i).value (Indreln.Compile.model M) δ) xs = true ↔
      xs ∈ denotes M δ rs h i :=
  Proofs.eval_declaration M δ rs h i xs

theorem value_eq :
    (declaration rs i).value (Indreln.Compile.model M) δ = characteristic (denotes M δ rs h) i :=
  applyPred_ext fun xs => (eval_declaration M δ rs h i xs).trans
    (Set.ext_iff.mp (congrFun (relations_characteristic (denotes M δ rs h)) i) xs).symm

theorem definitions_model (mono : ∀ δ, Monotone (consequences M δ rs)) :
    (definitions rs).model (Indreln.Compile.model M) = Positive.model M rs mono := by
  funext s c δ
  cases c with | rel i => exact value_eq M δ rs (mono δ) i

/-- On embedded finite blocks both definition batches have the same model. -/
theorem definitions_ofRule (B : Block F σ) :
    (definitions (B.rules.map ofRule)).model (Indreln.Compile.model (Indreln.Compile.model M)) =
      (Indreln.Compile.definitions B).model (Indreln.Compile.model M) :=
  (definitions_model _ _ (fun δ => monotone_ofRule M δ B)).trans (model_ofRule M B)

end Silmaril.Logic.Lem.Indreln.Positive.Compile
