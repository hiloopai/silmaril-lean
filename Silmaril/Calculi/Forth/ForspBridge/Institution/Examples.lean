module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Open
public import Silmaril.Calculi.Forth.ForspBridge.Views.Institution
public import Silmaril.Calculi.Forth.Institution.Open.Examples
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

/-- Pushing a literal before a missing call changes the faulting stack,
which the legacy view discards. -/
theorem stackOnly_loses_fault_stack (a : X.alphabet.Atom)
    (hx : M.guest.target.rules.dict (M.guest.names.name x) = none) (w : M.guest.target.World) :
    let φ : Institution.Sentence X.alphabet := .eq [.call x] [.lit a, .call x]
    M.stackHost.Sat (sentence φ) ∧ ¬ M.host.Sat (sentence φ) :=
  Proofs.losesStack M a hx w

/-- The running countdown example, with the same compiled dictionary. -/
def countdown : Model ⟨⟨Nat, String, Unit⟩⟩ := Model.concrete loop (Effects.graph count)

example : countdown.host.Sat (sentence (.eq [.call "y"] [.call "z"])) :=
  missing_equation countdown rfl rfl

example : ¬ countdown.host.Sat (sentence (.le [.call "y"] [])) :=
  missing_not_skip countdown rfl ⟨[], (3 : Nat)⟩

example :
    let φ : Institution.Sentence ⟨Nat, String, Unit⟩ := .eq [.call "absent"] [.lit 9, .call "absent"]
    countdown.stackHost.Sat (sentence φ) ∧ ¬ countdown.host.Sat (sentence φ) :=
  stackOnly_loses_fault_stack countdown 9 rfl (3 : Nat)

/-- Inline the recursive entry once. The interpreted Forsp arrows coincide
on every input, before fixing a primitive specification. -/
theorem inline_countdown :
    countdown.compiledArrow [.call "choose"] =
      countdown.compiledArrow [.prim (), .branch "choose" "stop"] :=
  (countdown.open_eq_iff _ _).mp (countdown.guest.open_inline "choose" _ rfl)

open Institution.Examples (publicSig proxy polling invoke expanded)

/-- The public opcodes alias one effect. Both dictionary addresses are
flipped by the model. The target implements the private dictionary. -/
abbrev poll : Model ⟨publicSig⟩ where
  guest := proxy
  injective := by intro a b h; cases a <;> cases b <;> simp_all
  target := ⟨[(true, [.prim (), .branch true false]), (false, [])],
    fun _ _ => .error .invalidOperand, id⟩
  implements := by
    apply congrArg (fun d => Effects.Rules.mk d id)
    funext b; cases b <;> rfl

theorem inline_poll : poll.compiledArrow invoke = poll.compiledArrow expanded :=
  (poll.open_eq_iff invoke expanded).mp Institution.Examples.inline_poll

/-- One compiled recursive program and one input have all four possibilities. -/
theorem poll_paths :
    let u := poll.compiledArrow invoke (.ok ⟨[], 0⟩)
    Denotation.Returns polling.spec u (.ok ⟨[true], 2⟩) ∧
    Denotation.Returns polling.spec u (.error .invalidOperand ⟨[false], 3⟩) ∧
    Denotation.MayBlock polling.spec u ∧ Denotation.MayDiverge polling.spec u := by
  rw [Model.compiledArrow_eq]
  exact ⟨Denotation.Examples.success, Denotation.Examples.failure,
    Denotation.Examples.mayBlock, Denotation.Examples.mayDiverge⟩

end Silmaril.Calculi.Forth.ForspBridge.Examples
