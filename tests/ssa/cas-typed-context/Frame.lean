module

import Silmaril.SSA.CASTypedContext.Thms

namespace SSA
open CASChoice CASChoiceTyping CASTypedContext Designated.Ref
open scoped ProdAlg

-- The empty-to-empty hole from §6 with the Boolean pure test.
example (φ : Fx) :
    let P := tested ℕ
    let Ax : CAx P.threads := fun _ _ _ _ => False
    Typed P Ax .emp φ flipCas ∧ Typed P Ax .emp φ (primitive P) :=
  ⟨flipCas_der _ _ φ, primitive_der _ _ _ φ⟩

-- A hole requiring nothing can be used where the surrounding child
-- must retain an obligation. This is the actual context frame rule.
example (P : Pure ℕ) (Ax : CAx P.threads) (τ : P.sig.Ty) (F : CAssn P.threads []) (φ : Fx) :
    At P Ax .emp φ (.hole (l' := .arr τ)) F.wk φ F := by
  let L : LTyR P.threads.parts [] (.arr τ) := .arr τ .emp φ
  have h : RunOrder.Ref.CCtxDer (specs P) (effects P) Ax (fun _ => Ref.CRuleD16.NoRoInv)
      L .emp (.reg (L.star F) (.hole (ξ' := .nil)) (Assn.emp.star F)) := .frameReg .hole F
  simp only [L, LTyR.star, emp_star] at h
  exact h

end SSA
