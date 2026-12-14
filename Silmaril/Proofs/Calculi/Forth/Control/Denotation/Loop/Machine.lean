module

public import Silmaril.Calculi.Forth.Control.Denotation.Defs
public import Silmaril.Semantics.Elgot.Transfer.Thms

/-!
# Marking the back edge of one loop

A router may itself contain nested loops. Mark entry to the selected
outer loop without inspecting names or mistaking a nested call for its
back edge. Erasing the marks commutes with one actual Forth step.
-/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Proofs.Loop

open Elgot

abbrev Config (α Φ W : Type) := Effects.Config (Cell α) (Name α Φ) (Prim Φ) W
abbrev Reply (α W : Type) := Effects.Reply (Cell α) W

/-- The depth counts empty frames pending below the whole marked loop. -/
inductive Phase (α Φ W : Type)
  | head (s : Store α W) (d : Nat)
  | test (s : Store α W) (d : Nat)
  | enter (localBlock : Bool) (s : Store α W) (d : Nat)
  | run (c : Config α Φ W) (d : Nat)
  | drain (s : Store α W) (d : Nat)

universe v
variable {α Φ W : Type} {m : Type → Type v}
variable (n : Nat) (router : Program α Φ)

/-- Put the tail call after the *last* frame of an isolated router. -/
def plug (d : Nat) (ws : Program α Φ) : List (Program α Φ) → Program α Φ × List (Program α Φ)
  | [] => (ws ++ [.call (.loop n router)], List.replicate d [])
  | u :: us =>
    let k := plug d u us
    (ws, k.1 :: k.2)

def decode : Phase α Φ W → Config α Φ W
  | .head s d => ⟨⟨op (.localExit n) ++ choose (router ++ [.call (.loop n router)]) [],
      s.stack, List.replicate d []⟩, s.world⟩
  | .test s d => ⟨⟨choose (router ++ [.call (.loop n router)]) [],
      s.stack, List.replicate d []⟩, s.world⟩
  | .enter b s d => ⟨⟨[.call (if b then .block (router ++ [.call (.loop n router)]) else .block [])],
      s.stack, List.replicate d []⟩, s.world⟩
  | .run c d =>
    let k := plug n router d c.state.code c.state.kont
    ⟨⟨k.1, c.state.stack, k.2⟩, c.world⟩
  | .drain s d => ⟨⟨[], s.stack, List.replicate d []⟩, s.world⟩

/-- Success enters the next phase. A fault exits the entire computation. -/
def next {X : Type} (k : Store α W → X) : Reply α W → Reply α W ⊕ X
  | .ok st => .inr (k st)
  | .error e st => .inl (.error e st)

variable [Monad m] (h : Effects.HandlerM m (Cell α) (Prim Φ) W)

def step : Phase α Φ W → m (Reply α W ⊕ Phase α Φ W)
  | .head s d => h (.stack (.localExit n)) s >>= pure ∘ next (fun t => .test t d)
  | .test ⟨[], w⟩ _ => pure (.inl (.error .underflow ⟨[], w⟩))
  | .test ⟨x :: xs, w⟩ d => pure (.inr (.enter ((rules (Φ := Φ)).test x) ⟨xs, w⟩ (d + 1)))
  | .enter true s d => pure (.inr (.run (.start router s.stack s.world) (d + 1)))
  | .enter false s d => pure (.inr (.drain s (d + 1)))
  | .run c d => Effects.stepM rules h c >>= pure ∘ Sum.elim
      (next (fun t => .head t (d + 1))) (fun c' => .inr (.run c' d))
  | .drain s 0 => pure (.inl (.ok s))
  | .drain s (d + 1) => pure (.inr (.drain s d))

variable [LawfulMonad m]

open Effects (stepM dispatch resume)

private theorem run_square (c : Config α Φ W) (d : Nat) :
    stepM rules h (decode n router (.run c d)) =
      (step n router h (.run c d) >>= pure ∘ Sum.map id (decode n router)) := by
  rcases c with ⟨⟨ws, xs, ks⟩, w⟩
  cases ws with
  | nil => cases ks <;>
      simp [decode, plug, step, stepM, dispatch, rules, next, List.replicate_succ]
  | cons a ws =>
    cases a with
    | lit x => cases ks <;> simp [decode, plug, step, stepM, dispatch]
    | call k => cases ks <;> cases k <;> simp [decode, plug, step, stepM, dispatch, rules]
    | branch y z => cases ks <;> cases xs <;>
        simp [decode, plug, step, stepM, dispatch, next]
    | prim p =>
      cases ks <;>
        simp only [decode, plug, List.cons_append, step, stepM, dispatch, Effects.Config.store,
          bind_assoc, pure_bind, Function.comp_apply] <;>
        apply bind_congr <;> intro a <;> cases a <;> rfl

theorem square (x : Phase α Φ W) :
    stepM rules h (decode n router x) = (step n router h x >>= pure ∘ Sum.map id (decode n router)) := by
  cases x with
  | run c d => exact run_square n router h c d
  | drain s d => cases d <;> simp [step, decode, List.replicate_succ, stepM, dispatch]
  | test s d =>
    rcases s with ⟨_ | ⟨a, xs⟩, w⟩ <;> simp [step, decode, choose, stepM, dispatch, List.replicate_succ]
  | enter b s d =>
    cases b <;> simp [step, decode, plug, Effects.Config.start, stepM, dispatch, rules, List.replicate_succ]
  | head s d =>
    simp only [step, decode, op, List.cons_append, List.nil_append, stepM, dispatch,
      Effects.Config.store, bind_assoc, pure_bind, Function.comp_apply]
    apply bind_congr
    intro r
    cases r <;> rfl

end Silmaril.Calculi.Forth.Control.Denotation.Proofs.Loop
