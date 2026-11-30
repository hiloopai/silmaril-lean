module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Projection

/-! Both continue injections enter the same feedback phase. -/

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
open Silmaril.Semantics.Brookes.Divergence

universe u

namespace Codiagonal

variable {Store : Type u} {A B : Type}
variable (seed : Pointed Store A) (body : A → Pointed Store ((B ⊕ A) ⊕ A))

private inductive Control (X : Type) {A : Type} (Y : A → Type) (B : Type)
  | seed : X → Control X Y B
  | body (a : A) : Y a → Control X Y B
  | feedback : A → Control X Y B
  | done : B → Control X Y B

private abbrev Core := Control seed.Control (fun a => (body a).Control) B

private def finish : (B ⊕ A) ⊕ A → Core seed body
  | .inl (.inl b) => .done b
  | .inl (.inr a) => .feedback a
  | .inr a => .feedback a

private def bodyView (a : A) (x : (body a).Control) : Core seed body :=
  match (body a).machine.inspect x with
  | .inl result => finish seed body result
  | .inr _ => .body a x

private def core : Machine Store (Core seed body) B where
  inspect
    | .seed x => match seed.machine.inspect x with
      | .inl a => .inr (Round.pure (bodyView seed body a (body a).entry))
      | .inr r => .inr (r.map .seed)
    | .body a x => match (body a).machine.inspect x with
      | .inl (.inl (.inl b)) => .inl b
      | .inl (.inl (.inr a')) | .inl (.inr a') =>
        .inr (Round.pure (bodyView seed body a' (body a').entry))
      | .inr r => .inr (r.map (bodyView seed body a))
    | .feedback a => .inr (Round.pure (bodyView seed body a (body a).entry))
    | .done b => .inl b

private def nestedView : (codiagonalNested seed body).Control → Core seed body
  | .inl x => .seed x
  | .inr ⟨a, .inl ()⟩ => bodyView seed body a (body a).entry
  | .inr ⟨_, .inr ⟨a, x⟩⟩ => bodyView seed body a x

private def nestedRank : (codiagonalNested seed body).Control → Nat
  | .inr ⟨_, .inl _⟩ => 1
  | _ => 0

private def flatView : (codiagonalFlat seed body).Control → Core seed body
  | .inl x => .seed x
  | .inr ⟨a, .inl x⟩ => bodyView seed body a x
  | .inr ⟨_, .inr ⟨.inl ba, ()⟩⟩ => finish seed body (.inl ba)
  | .inr ⟨_, .inr ⟨.inr a, .inl ()⟩⟩ => .feedback a
  | .inr ⟨_, .inr ⟨.inr _, .inr ⟨a, ()⟩⟩⟩ => .feedback a

private def flatRank : (codiagonalFlat seed body).Control → Nat
  | .inr ⟨a, .inl x⟩ => match (body a).machine.inspect x with
      | .inl _ => 2
      | .inr _ => 0
  | .inr ⟨_, .inr ⟨.inr _, .inl _⟩⟩ => 1
  | _ => 0

open Projection (round_map_map round_map_pure)

local macro "finishRound" : tactic =>
  `(tactic| (try simp only [round_map_pure, round_map_map, Function.comp_def, Sum.elim]) <;>
    (repeat (first | erw [round_map_pure] | erw [round_map_map])) <;> rfl)

local macro "unfoldScheduler" : tactic =>
  `(tactic| simp only [codiagonalNested, codiagonalFlat, codiagonalBranch, Pointed.iterate, Pointed.bind,
    Pointed.map, Pointed.returning, Machine.iterateMachines, Machine.bind, Machine.indexed,
    Machine.feedback, Machine.returning, Sum.map, Sum.elim, id, round_map_map, round_map_pure,
    Function.comp_def])

private def nested : Projection (codiagonalNested seed body).machine (core seed body) where
  view := nestedView seed body
  rank := nestedRank seed body
  classify := by
    intro state
    rcases state with x | ⟨outer, ⟨⟩ | ⟨a, x⟩⟩
    · left
      cases h : seed.machine.inspect x <;>
        (unfoldScheduler; simp [h, nestedView, core] <;> finishRound)
    · right
      refine ⟨.inr ⟨outer, .inr ⟨outer, (body outer).entry⟩⟩, ?_, rfl, Nat.zero_lt_one⟩
      unfoldScheduler
    · left
      unfoldScheduler
      cases h : (body a).machine.inspect x with
      | inl result =>
        rcases result with (b | a') | a' <;>
          simp [h, nestedView, bodyView, finish, core] <;> finishRound
      | inr r =>
        simp [h, nestedView, bodyView, core] <;> finishRound

private def flat : Projection (codiagonalFlat seed body).machine (core seed body) where
  view := flatView seed body
  rank := flatRank seed body
  classify := by
    intro state
    rcases state with x | ⟨a, x | ⟨ba | a', k⟩⟩
    · left
      cases h : seed.machine.inspect x <;>
        (unfoldScheduler; simp [h, flatView, core] <;> finishRound)
    · unfoldScheduler
      cases h : (body a).machine.inspect x with
      | inl result =>
        rcases result with ba | a'
        · right
          refine ⟨.inr ⟨a, .inr ⟨.inl ba, ()⟩⟩, ?_, ?_, ?_⟩
          · finishRound
          · simp [h, flatView, bodyView]
          · simp [h, flatRank]
        · right
          refine ⟨.inr ⟨a, .inr ⟨.inr a', .inl ()⟩⟩, ?_, ?_, ?_⟩
          · finishRound
          · simp [h, flatView, bodyView, finish]
          · simp [h, flatRank]
      | inr r =>
        left
        simp [h, flatView, bodyView, core] <;> finishRound
    · cases k
      left
      unfoldScheduler
      rcases ba with b | a'
      · rfl
      · simp [flatView, finish, core] <;> finishRound
    · rcases k with ⟨⟩ | ⟨a'', ⟨⟩⟩
      · right
        refine ⟨.inr ⟨a, .inr ⟨.inr a', .inr ⟨a', ()⟩⟩⟩, ?_, rfl, Nat.zero_lt_one⟩
        unfoldScheduler
      · left
        unfoldScheduler
        simp [flatView, core] <;> finishRound

theorem compare : (codiagonalNested seed body).MutuallySimulates (codiagonalFlat seed body) :=
  Projection.compare (nested seed body) (flat seed body) rfl

end Codiagonal

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback
