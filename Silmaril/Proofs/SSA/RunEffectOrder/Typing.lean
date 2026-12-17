module

public import Silmaril.SSA.RunEffectRules.Guards.Thms

/-! Identify the typing steps of Neel Krishnaswami's revised concurrent
calculus. Deterministic composition settles every test except ro-inv. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open Designated Designated.Ref Designated.SC Nom
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}
  {c : SSA.Ref.CRuleD16} {j : CJudg T 𝓔} {X : CJudg T 𝓔 → Prop}

theorem typing_guard (seq : BindLaw T .det) (loop : IterLaw T .det)
    (step : RunOrder.Ref.CStep Sg.lift 𝓔 Ax X c j)
    (ty : j.IsTy) (inv : c = .roInv → Guard .roInv j) : Guard c j := by
  cases c <;> try exact trivial
  case roInv => exact inv rfl
  case fixUnif => cases step; exact ty.elim
  all_goals cases j <;> first | exact trivial | exact ty.elim | exact regionSeq_of_bind seq |
    exact labelSeq_of_laws seq loop

end SSA.RunEffects.Judgment.Proofs
