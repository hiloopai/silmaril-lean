module

public import Silmaril.Calculi.ForspTyped.Partial.Defs
import Silmaril.Proofs.Calculi.ForspTyped.FixedPoint

/-! # Composing untyped code at instruction boundaries -/

namespace Silmaril.Calculi.ForspTyped.Partial.Proofs

open Forsp

variable {S D P W : Type} [DecidableEq S] {rules : Rules S W} {app : Calls S D P W}
variable {xs : List (Obj S D P)} {v : Obj S D P}

private theorem single (hv : v ≠ .sym rules.quote) :
    ∃ f, ∀ rest, interpret rules app (.pair v rest) = seq f (interpret rules app rest) := by
  cases v with
  | sym x =>
    have ne : x ≠ rules.quote := fun eq => hv (eq ▸ rfl)
    refine ⟨resolve app x, fun rest => ?_⟩
    rw [interpret.eq_def]
    simp only [ne, ↓reduceIte]
  | nil | pair => exact ⟨capture rules _, fun _ => rfl⟩
  | data | prim | closure => exact ⟨push _, fun _ => rfl⟩

public theorem interpret_append (hx : Boundary rules.quote xs) (ys : List (Obj S D P)) :
    interpret rules app (.list (xs ++ ys)) =
      seq (interpret rules app (.list xs)) (interpret rules app (.list ys)) := by
  induction hx with
  | nil => exact (pure_seq _).symm
  | @word v xs hv _ ih =>
    obtain ⟨f, hf⟩ := single (app := app) hv
    change interpret rules app (.pair v (.list (xs ++ ys))) =
      seq (interpret rules app (.pair v (.list xs))) _
    rw [hf, hf, ih, seq_assoc]
  | @quote datum xs _ ih =>
    change interpret rules app (.pair (.sym rules.quote) (.pair datum (.list (xs ++ ys)))) =
      seq (interpret rules app (.pair (.sym rules.quote) (.pair datum (.list xs)))) _
    simp only [interpret, ↓reduceIte, ih, seq_assoc]

end Silmaril.Calculi.ForspTyped.Partial.Proofs
