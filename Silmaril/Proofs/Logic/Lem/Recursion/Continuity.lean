module

public import Silmaril.Logic.Lem.Recursion.Defs
public import Silmaril.Semantics.Domain.Parameterized.Indexed.Thms

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core OmegaCompletePartialOrder

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {S : Signature n k} {δ : TyEnv n}
  {Γ : Ctx n d} {b : Ty n}

theorem continuous (M : Model F) (t : Body F S Γ b) (ρ : Env δ Γ) :
    ωScottContinuous (fun f : Table S δ Part => t.run M f ρ) := by
  induction t with
  | ret t => exact ωScottContinuous.const
  | branch p yes no hy hn =>
    simp only [Body.run]
    split
    · exact hy ρ
    · exact hn ρ
  | call i arg next ih =>
    exact ContinuousHom.ωScottContinuous.bind
      (ωScottContinuous.apply (⟨i, arg.eval M δ ρ⟩ : Key S δ))
      (ωScottContinuous.of_apply₂ fun v => ih (ρ.push v))

end Silmaril.Logic.Lem.Recursion.Proofs
