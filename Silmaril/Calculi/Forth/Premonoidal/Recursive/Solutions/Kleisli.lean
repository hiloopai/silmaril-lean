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

/-- The prefix handler provides locality in the typed encoding contract. -/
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

/-- At every tail, the solved prefix acts like an actual dictionary
call in the independent open interpreter. -/
theorem calls_eq_lower (hm : Realizes raw h) {n : N} {i o : Shape T}
    (hp : CallType sig n i o) (x : Stack S i) (w : W) :
    Denotation.calls rules raw n ⟨x.val, w⟩ =
      Typed.Open.lower ((((stackLayout S).lift (J (StateT W m))).instantiate
        (names rules b h n) hp).of x : StateT W m (Stack S o)) w := by
  have he := code_eq rules b hm (.cons (.call hp) .nil) x w
  simp only [run, meaning_code rules b hm, Model.code, Model.instruction,
    CategoryTheory.Category.comp_id, ← bind_pure_comp] at he
  exact he

end Silmaril.Calculi.Forth.Premonoidal.Recursive
