module

public import Silmaril.Logic.Lem.Numeric.Expression.Defs
public import Silmaril.Logic.Lem.Numeric.Vector.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Proofs

open Core (Term Fragment TypeModel TyEnv Env Model)

variable {T : TypeModel} {F : Fragment} {M : @Model (Vector.types T) F} {k n d : Nat}
  {cs : List (Constraint k)} {Γ : Context n k d} {a : Ty n k}

private theorem eval_cast [TypeModel] {G : Core.Ctx n d} (N : Model F) (δ : TyEnv n)
    (ρ : Env δ G) {x y : Core.Ty n} (h : x = y) (t : Term F G x) :
    (h ▸ t).eval N δ ρ = h ▸ t.eval N δ ρ := by cases h; rfl

theorem eval_lower (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
    (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (e : Expr F cs Γ a) (ν : Assignment k) (ok : Satisfies cs ν)
    (δ : TyEnv n) (ρ : @Env _ _ (Vector.types T) δ (Γ ν)) :
    letI := Vector.types T
    (e.lower D.hom V.hom ν ok).eval M δ ρ = e.eval M ν ok δ ρ := by
  letI := Vector.types T
  induction e with
  | leaf _ | primitive _ => rfl
  | lam _ ih => exact funext fun x => ih (ρ.push x)
  | app _ _ hf hx => exact congr (hf ρ) (hx ρ)
  | convert _ _ ih => simp only [Expr.lower, Expr.eval, eval_cast, ih]
  | cond a => exact D.eval δ (Core.Data.cond (a.erase ν)) ρ
  | pair a b => exact D.eval δ (Core.Data.pair (a.erase ν) (b.erase ν)) ρ
  | size w => exact D.eval δ (Core.Data.numeral (w.eval ν)) ρ
  | bit b => exact V.eval δ (Vector.bitLit b) ρ
  | literal w xs ih =>
    exact (Vector.eval_build V δ ρ _ w (fun i => (xs i).lower D.hom V.hom ν ok)).trans (funext fun i => ih i ρ)
  | index xs i lt ih => exact congr (Vector.eval_get V δ ρ _ _ ⟨i.eval ν, lt ν ok⟩) (ih ρ)
  | slice xs lo hi count end_eq fits ih =>
    have h := Nat.le_trans (Nat.le_of_eq (end_eq ν ok)) (fits ν ok)
    exact congr (Vector.eval_sub V δ ρ _ _ (lo.eval ν) (count.eval ν) h) (ih ρ)

end Silmaril.Logic.Lem.Numeric.Proofs
