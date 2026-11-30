module
public import Silmaril.Formats.Lemon.Runtime.Execution.Defs

namespace Silmaril.Formats.Lemon.Runtime.Proofs

variable {C A K S R T V W O : Type}

private theorem cleanup_sound (hooks : Hooks C A K S R T V W O) (context : C) (extra : Option A)
    (stack : List (Entry K S V)) (world : W) :
    let result := hooks.cleanup context extra stack world
    Cleanup hooks.handler context extra stack world result.1 result.2 := by
  induction stack generalizing world with
  | nil => exact .nil world
  | cons entry stack ih =>
    cases h : hooks.discard context extra entry world with
    | mk middle effects =>
      simp only [Hooks.cleanup, h]
      exact .cons h (ih middle)

private theorem overflow_sound (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T)
    (stack : List (Entry K S V)) (world : W) (full : stack.length + 1 = capacity)
    (action : (∃ major minor target, input = .token major minor ∧
      machine.decide (machine.top stack) input = .shift target) ∨
      (∃ rule, machine.decide (machine.top stack) input = .reduce rule 0)) :
    let report := hooks.onOverflow context extra stack world
    Feed machine hooks.handler capacity context extra input stack world
      report.state report.world report.events := by
  cases h : hooks.cleanup context (some extra) stack world with
  | mk middle events =>
    cases h' : hooks.overflow context extra middle with
    | mk after effects =>
      simp only [Hooks.onOverflow, h, h']
      have cleaned := cleanup_sound hooks context (some extra) stack world
      rw [h] at cleaned
      exact .overflow full action cleaned h'


public theorem runFeed_sound (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity : Nat) (context : C) (extra : A) (input : Input S T)
    (fuel : Nat) (stack : List (Entry K S V)) (world : W) :
    let report := runFeed machine hooks capacity context extra input fuel stack world
    stack.length + 1 ≤ capacity → report.halt.returned →
    Feed machine hooks.handler capacity context extra input stack world
      report.state report.world report.events := by
  dsimp only
  fun_induction runFeed machine hooks capacity context extra input fuel stack world with
  | case1 => intro _ impossible; exact False.elim impossible
  | case2 => intro _ impossible; exact False.elim impossible
  | case3 => intro _ impossible; exact False.elim impossible
  | case4 => intro _ impossible; exact False.elim impossible
  | case5 _ stack world target action major minor token _ full =>
    intro _ _
    exact overflow_sound machine hooks capacity context extra input stack world full
      (Or.inl ⟨major, minor, target, token, action⟩)
  | case6 _ _ _ _ action _ _ token _ notFull =>
    intro fit _
    exact .shift token (by omega) action
  | case7 => intro _ impossible; exact False.elim impossible
  | case8 _ stack world rule arity action enough rest full =>
    intro fit _
    have dropFull : (stack.drop arity).length + 1 = capacity := full
    have empty : arity = 0 := by
      simp only [List.length_drop] at dropFull
      omega
    subst arity
    exact overflow_sound machine hooks capacity context extra input stack world
      (by simpa using dropFull) (Or.inr ⟨rule, action⟩)
  | case9 => intro _ impossible; exact False.elim impossible
  | case10 _ stack _ _ arity action enough rest notFull target _ _ _ _ applyHook _ ih =>
    intro fit returned
    have notFull' : (stack.drop arity).length + 1 ≠ capacity := notFull
    have room : (stack.drop arity).length + 1 < capacity := by
      simp only [List.length_drop] at notFull' ⊢
      omega
    exact .reduce action (Nat.le_of_not_gt enough) room applyHook
      (ih (Nat.succ_le_of_lt room) returned)
  | case11 _ _ _ _ _ applyHook action =>
    exact fun _ _ => .accept action applyHook
  | case12 => intro _ impossible; exact False.elim impossible
  | case13 _ _ _ action _ _ onError _ _ onDiscard =>
    exact fun _ _ => .error action onError onDiscard

end Silmaril.Formats.Lemon.Runtime.Proofs
