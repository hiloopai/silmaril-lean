module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Thms
public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Adequacy.Solution
public import Silmaril.Calculi.Forth.Typed.Interpretation.Elgot
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Solutions.Frames

/-! # Framing and the dictionary solution chosen by stateful Kleisli iteration -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open Typed Concrete

variable {A P T W N : Type} {S : Spec A P T} {sig : Signatures N T}
  {m : Type → Type} [Monad m] [LawfulMonad m]

/-- No iteration or common raw handler is required for local framing. -/
theorem frame_laws (t : A → Bool) (h : Prefix S m) : FrameLaws (model t h) :=
  SolutionProofs.frame_laws t h

variable {raw : Effects.HandlerM m A P W} {h : Prefix S (StateT W m)}

/-- Prefix locality is built into the handler, not into the encoding relation. -/
theorem realizes_iff_encodes :
    Realizes raw h ↔ Typed.Open.Encodes raw (handler h) := by
  simp only [Realizes, Typed.Open.Encodes, Typed.Open.lower, ← bind_pure_comp]
  rfl

variable [Elgot.Iterate m] [Elgot.LawfulElgotMonad m] (rules : Effects.Rules A N P)
  (b : Bodies S sig rules.dict)

theorem names_solve (hm : Realizes raw h) :
    Solves (model rules.test h) b (names rules b h) := by
  funext n e ok
  exact (names_solution rules b hm n e ok).symm

end Silmaril.Calculi.Forth.Premonoidal.Recursive
