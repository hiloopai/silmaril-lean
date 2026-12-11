module

public import Silmaril.Logic.Lem.Pattern.Thms
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

/-! # Covered pattern matches in the internal HOL models induced by Core -/

public section

namespace Silmaril.Logic.Lem.Pattern

open Core Core.ToHOL

variable [TypeModel] [Observations] {F : Fragment} {n : Nat} {a r : Ty n} {l : Locals n}
  {M : Model F} {cs : List (Clause M l a r)}

/-- The total match has exactly the encoded value of its first matching clause. -/
theorem Covers.hol_eval_iff (h : Covers cs) (D : Includes M Data.model)
    (u : Term F l.ctx a) (δ : TyEnv n) (ρ : Env δ l.ctx)
    (free : @HOL.FreeEnv _ (families F δ)) (z : @HOL.DenoteTy _ (families F δ) (ty F r)) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F l.ctx) free (env F δ ρ)
      (term (compileTotal D u cs h).erase) (ty F r) z ↔
        ∃ i y, First δ ρ (u.eval M δ ρ) cs i y ∧ z = encode F δ r y := by
  rw [eval_iff]
  exact ⟨fun e => let ⟨i, hi⟩ := (compileTotal_iff D δ ρ u h).mp rfl; ⟨i, _, hi, e⟩,
    fun ⟨_, _, hi, e⟩ => e.trans (congrArg _ ((compileTotal_iff D δ ρ u h).mpr ⟨_, hi⟩).symm)⟩

end Silmaril.Logic.Lem.Pattern
