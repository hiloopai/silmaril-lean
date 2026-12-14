module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Open
public import Silmaril.Calculi.Forth.ForspBridge.Examples
import Silmaril.Proofs.Calculi.Forth.ForspBridge.Examples

/-! # Equation and failed refinement at the calling convention -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge.Examples

variable {X : Vocabulary} (M : Model X) {x y : X.alphabet.Name}

/-- Missing names give the same guest fault on every input. -/
theorem missing_equation (hx : M.guest.target.rules.dict (M.guest.names.name x) = none)
    (hy : M.guest.target.rules.dict (M.guest.names.name y) = none) :
    M.host.Sat (sentence (.eq [.call x] [.call y])) :=
  Proofs.missingEquation M hx hy

/-- A fault is observable, so a missing call does not refine empty code. -/
theorem missing_not_skip (hx : M.guest.target.rules.dict (M.guest.names.name x) = none)
    (s : M.guest.target.Store) :
    ¬ M.host.Sat (sentence (.le [.call x] [])) :=
  Proofs.missingNotSkip M hx s

/-- The running countdown example, with the same compiled dictionary. -/
def countdown : Model ⟨⟨Nat, String, Unit⟩⟩ := Model.concrete loop (Effects.graph count)

example : countdown.host.Sat (sentence (.eq [.call "y"] [.call "z"])) :=
  missing_equation countdown rfl rfl

example : ¬ countdown.host.Sat (sentence (.le [.call "y"] [])) :=
  missing_not_skip countdown rfl ⟨[], (3 : Nat)⟩

/-- Inline the recursive entry once. The interpreted Forsp arrows coincide
on every input, before fixing a primitive specification. -/
theorem inline_countdown :
    countdown.compiledArrow [.call "choose"] =
      countdown.compiledArrow [.prim (), .branch "choose" "stop"] :=
  (countdown.open_eq_iff _ _).mp (countdown.guest.open_inline "choose" _ rfl)

end Silmaril.Calculi.Forth.ForspBridge.Examples
