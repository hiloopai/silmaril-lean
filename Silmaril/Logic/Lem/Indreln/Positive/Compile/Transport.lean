module

public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Inputs
public import Silmaril.Logic.Lem.Indreln.Transport.Thms
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

/-! # Fixed-input predicates under changes of the preceding signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Positive
open Core
variable {n m : Nat} {σ : Signature n m} {I : Telescope n}
  {F G : Fragment} (f : Hom F G) (rs : List (Clause F σ I))

def Clause.map (r : Clause F σ I) : Clause G σ I :=
  ⟨r.locals, r.premise.map f, r.head.map f⟩

variable {T : TypeModel} (M : @Model T G) (δ : TyEnv n) (ds : Env δ I.types) (X : Relations T σ δ)

theorem closedAt_map :
    ClosedAt M δ ds (rs.map (Clause.map f)) X ↔ ClosedAt (M.reduct f) δ ds rs X := by
  simp only [ClosedAt, List.forall_mem_map, Clause.enabledAt, Clause.resultAt, Clause.map, Term.eval_map, Atom.fact_map]

theorem Compile.withInputs_map (i : Fin m) :
    (Compile.withInputs (rs.map (Clause.map f)) i).value (Indreln.Compile.model M) δ =
      (Compile.withInputs rs i).value (Indreln.Compile.model (M.reduct f)) δ := by
  apply (Datatype.uncurried δ I.types (predicateTypes σ i)).injective
  exact funext fun ys => applyPred_ext fun xs => (Compile.eval_withInputs _ M δ ys i xs).trans
    ((forall_congr' fun Y => imp_congr_left (closedAt_map f rs M δ ys Y)).trans (Compile.eval_withInputs ..).symm)

end Silmaril.Logic.Lem.Indreln.Positive
