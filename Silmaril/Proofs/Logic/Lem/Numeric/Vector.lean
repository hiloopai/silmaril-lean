module

public import Silmaril.Logic.Lem.Numeric.Vector.Defs
public import Silmaril.Logic.Lem.Pattern.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Proofs

open Core (TypeModel Fragment Model Term TyEnv Env)

variable {T : TypeModel} {F : Fragment} {M : @Model (types T) F} {n d : Nat}
  {Γ : Core.Ctx n d} (V : @Pattern.Includes (types T) _ _ M (model T))

theorem eval_build (δ : TyEnv n) (ρ : @Env _ _ (types T) δ Γ)
    (a : Core.Ty n) (w : Nat) (ts : Fin w → Term F Γ a) :
    letI := types T
    (build V.hom a w ts).eval M δ ρ = fun i => (ts i).eval M δ ρ := by
  letI := types T
  induction w with
  | zero => exact funext fun i => i.elim0
  | succ w ih =>
    simp only [build, Term.eval, Pattern.Includes.eval, ih]
    exact funext (Fin.cases rfl fun _ => rfl)

end Silmaril.Logic.Lem.Numeric.Vector.Proofs
