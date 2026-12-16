module

public import Silmaril.SSA.Krishnaswami.Dom.ContMonad.Thms

/-! # Continuous answer transformers (*SSA v2*, `lab-sigma.md` §§3, 4.4 and 7)

An answer can itself be a space of admissible predicates on heaps.
Only its order, least element and joins of increasing ω-chains are needed.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

open OmegaCompletePartialOrder

universe u
variable {R X Y : Type u} [OmegaCompletePartialOrder R]

/-- Continuations assign an answer to each exit. -/
abbrev Transformer (R X : Type u) [OmegaCompletePartialOrder R] := (X → R) →𝒄 R

/-- Return to the selected exit. -/
def ret (x : X) : Transformer R X := ContinuousHom.ofFun (fun k => k x)

/-- Compose by substituting the family of answers at the exits. -/
def bind (t : Transformer R X) (s : X → Transformer R Y) : Transformer R Y :=
  t.comp (ContinuousHom.ofFun (fun k x => s x k)
    (ωScottContinuous.of_apply₂ fun x => (s x).ωScottContinuous))

/-- The least transformer never produces a positive answer. -/
scoped instance transformerBot [OrderBot R] : OrderBot (Transformer R X) where
  bot := ContinuousHom.const ⊥
  bot_le _ _ := bot_le

/-- The body receives an exit continuation and the current approximation on back edges. -/
def unfold (b : X → Transformer R (Y ⊕ X)) (k : Y → R) (v : X → R) (x : X) : R :=
  b x (Sum.elim k v)

end Silmaril.SSA.AssertionSigma
