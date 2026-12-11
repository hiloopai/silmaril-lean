module

public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Thms
public import Silmaril.Logic.Lem.Indreln.Binders.Thms
public import Silmaril.Logic.Lem.Classes.Passing.Thms

/-! # Fixed inputs of a simultaneous least predicate -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Compile
open Core Binders
open Indreln.Compile (Formula language intersectionIn)

variable {n m d : Nat} {F : Fragment} {T : TypeModel} {σ : Signature n m} {I : Telescope n}
  {Γ : Ctx n d} (rs : List (Clause F σ I))

/-- Supply the same inputs to every rule, outside the quantification
over candidates. Only the rule locals are universally bound per row. -/
def test (r : Ren I.types Γ) (p : Ren (predicateTypes σ) Γ) : Formula F Γ :=
  Term.apps (rename p (Classes.abstractArgs I.types (clauses rs))) r.var

def withInputs (i : Fin m) :
    Term (language F) (Fin.elim0 : Ctx n 0) (Ty.arrows I.types (predicateTypes σ i)) :=
  Classes.abstractArgs I.types (rename (inner Fin.elim0 I.types) (intersectionIn I.types (test rs) i))

variable (M : Model F) (δ : TyEnv n)

theorem eval_test (r : Ren I.types Γ) (p : Ren (predicateTypes σ) Γ) (ρ : Env δ Γ) :
    (test rs r p).eval (Indreln.Compile.model M) δ ρ = true ↔
      ClosedAt M δ (r.pull ρ) rs (relations (p.pull ρ)) := by
  simp only [test, Term.eval_apps, eval_var, eval_rename, Classes.eval_abstractArgs, eval_clausesAt]

variable (ds : Env δ I.types) (i : Fin m)

theorem eval_withInputs (xs : Args T σ δ i) :
    applyPred (σ i).types (Curried.uncurry δ _ _ ((withInputs rs i).value (Indreln.Compile.model M) δ) ds) xs = true ↔
      ∀ X, ClosedAt M δ ds rs X → xs ∈ X i := by
  rw [withInputs, Term.value, Classes.eval_abstractArgs, eval_rename, pull_inner]
  exact Indreln.Compile.eval_intersectionIn M δ _ (fun ys => ClosedAt M δ ys rs) (eval_test rs M δ) ds i xs

theorem valueAt (h : Monotone (consequencesAt M δ ds rs)) :
    Curried.uncurry δ _ _ ((withInputs rs i).value (Indreln.Compile.model M) δ) ds =
      characteristic (denotesAt M δ ds rs h) i :=
  applyPred_ext fun xs => ((eval_withInputs rs M δ ds i xs).trans (memAt_iff M δ ds rs h i xs).symm).trans
    (Set.ext_iff.mp (congrFun (relations_characteristic (denotesAt M δ ds rs h)) i) xs).symm

end Silmaril.Logic.Lem.Indreln.Positive.Compile
