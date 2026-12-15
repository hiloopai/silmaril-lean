module

public import Silmaril.SSA.MLIR.CF.Ordered.Thms

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open MLIR.Arith (Env Width)
open MLIR.CF (Frame)
open MLIR.CF.Ordered (runBlock)

universe u v w

variable {L : List Width → Type} {I R Γ Δ : List Width}
  {B : List Width → Type u} {C : List Width → Type v} {M : Type → Type w} [Monad M]

theorem runBlock_eq
    (nextB : ∀ {A}, L A → B (A ++ I)) (nextC : ∀ {A}, L A → C (A ++ I))
    (evalB : ∀ {A}, B A → Env A → M (Frame L ⊕ Env R))
    (evalC : ∀ {A}, C A → Env A → M (Frame L ⊕ Env R))
    (input : Env I)
    (hs : ∀ (fr : Frame L), evalB (nextB fr.label) (fr.args.append input) =
      evalC (nextC fr.label) (fr.args.append input))
    (fuel : Nat) (b : B Γ) (c : C Δ) (x : Env Γ) (y : Env Δ) (hc : evalB b x = evalC c y) :
    runBlock nextB evalB input fuel b x = runBlock nextC evalC input fuel c y := by
  induction fuel generalizing Γ Δ with
  | zero => rfl
  | succ fuel ih =>
    rw [runBlock, runBlock, hc]
    apply congrArg (bind (evalC c y))
    funext reply
    cases reply with
    | inl fr => exact ih _ _ _ _ (hs fr)
    | inr _ => rfl

end Silmaril.Proofs.MLIRSSA.CF
