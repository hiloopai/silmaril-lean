module

public import Silmaril.Logic.Lem.Recursion.WellFounded.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k} {δ : TyEnv n}

private theorem runOn_eq (M : Model F) {P : Key S δ → Prop} (f : Table S δ Id)
    {d : Nat} {Γ : Ctx n d} {b : Ty n} (t : Body F S Γ b) (ρ : Env δ Γ)
    (h : t.calls M P ρ) :
    t.runOn M (fun x _ => f x) ρ h = t.run M f ρ := by
  induction t with
  | ret t => rfl
  | branch p yes no hy hn =>
    simp only [Body.runOn, Body.run]
    split <;> apply_assumption
  | call i arg next ih => exact ih _ _

theorem evalWF_solves (g : Group F S) (M : Model F) (δ : TyEnv n)
    {r : Key S δ → Key S δ → Prop} (wf : WellFounded r) (h : g.Decreases M r) :
    g.Solves M (g.evalWF M δ wf h) := by
  funext x
  unfold Group.evalWF
  rw [WellFounded.fix_eq]
  exact (runOn_eq M _ _ _ (h x)).symm

end Silmaril.Logic.Lem.Recursion.Proofs
