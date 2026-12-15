module

public import Silmaril.SSA.MLIR.CF.Ordered.Thms

import Silmaril.Proofs.SSA.MLIRSSA.CF.Simulation

/-! Compositional validation for the existing MLIR ordered control-flow runner. -/

public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Env Width)
open MLIR.CF (Frame)
open MLIR.CF.Ordered (runBlock)

universe u v w

variable {L : List Width → Type} {I R Γ Δ : List Width}
  {B : List Width → Type u} {C : List Width → Type v} {M : Type → Type w} [Monad M]

/-- Compare different block representations in one effect model, even from distinct
initial scopes. Only the current outcomes and the successor outcomes with the
fixed entry suffix need agree. No commutativity or monad laws are needed. -/
theorem runBlock_eq
    (nextB : ∀ {A}, L A → B (A ++ I)) (nextC : ∀ {A}, L A → C (A ++ I))
    (evalB : ∀ {A}, B A → Env A → M (Frame L ⊕ Env R))
    (evalC : ∀ {A}, C A → Env A → M (Frame L ⊕ Env R))
    (input : Env I)
    (hs : ∀ (fr : Frame L), evalB (nextB fr.label) (fr.args.append input) =
      evalC (nextC fr.label) (fr.args.append input))
    (fuel : Nat) (b : B Γ) (c : C Δ) (x : Env Γ) (y : Env Δ) (hc : evalB b x = evalC c y) :
    runBlock nextB evalB input fuel b x = runBlock nextC evalC input fuel c y :=
  Proofs.MLIRSSA.CF.runBlock_eq nextB nextC evalB evalC input hs fuel b c x y hc

open MLIR.CF.Ordered (Cfg Block)

/-- Blockwise validation preserves the whole monadic result, including effects
before fuel exhaustion. The two CFGs may use different body languages. -/
theorem run_eq {P : List Width → List Width → Type u} {Q : List Width → List Width → Type v}
    (p : Cfg P L I R) (q : Cfg Q L I R)
    (ep : ∀ {A D}, P A D → Env A → M (Env D)) (eq : ∀ {A D}, Q A D → Env A → M (Env D))
    (x : Env I) (he : p.entry.eval ep x = q.entry.eval eq x)
    (hs : ∀ (fr : Frame L), (p.block fr.label).eval ep (fr.args.append x) =
      (q.block fr.label).eval eq (fr.args.append x)) (fuel : Nat) :
    p.run ep fuel x = q.run eq fuel x :=
  runBlock_eq (B := fun A => Block P L A R) (C := fun A => Block Q L A R)
    p.block q.block (Block.eval ep) (Block.eval eq) x hs fuel _ _ _ _ he

end Silmaril.MLIRSSA.CF
