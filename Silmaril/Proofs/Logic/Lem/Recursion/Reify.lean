module

public import Silmaril.Logic.Lem.Recursion.Lowering.Thms
public import Silmaril.Logic.Lem.Recursion.Reify.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d}
  {b : Ty n} {t : Term (F.sum S.fragment) Γ b} {r : Body F S Γ b}

theorem reifies_eval (h : Reifies F S t r) (N : Model (F.sum S.fragment)) (δ : TyEnv n) (ρ : Env δ Γ) :
    t.eval N δ ρ = r.run (N.reduct Hom.left) (S.table (N.reduct Hom.right) δ) ρ := by
  induction h with
  | ret t => exact t.eval_map _ _ _ _
  | tail i arg =>
    simp only [Signature.apply, Term.eval, Term.eval_map, Signature.eval_function]
    rfl
  | call i arg _ ih =>
    rw [Term.eval_letIn, ih]
    simp only [Signature.apply, Term.eval, Term.eval_map, Signature.eval_function]
    rfl

end Silmaril.Logic.Lem.Recursion.Proofs
