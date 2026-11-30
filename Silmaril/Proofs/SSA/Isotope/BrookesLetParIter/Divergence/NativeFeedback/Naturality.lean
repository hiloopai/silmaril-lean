module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Projection

/-! The continuation runs at the same store whether started inside or after feedback. -/

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
open Silmaril.Semantics.Brookes.Divergence

universe u

namespace Naturality

variable {Store : Type u} {A B C : Type}
variable (seed : Pointed Store A) (body : A → Pointed Store (B ⊕ A)) (k : B → Pointed Store C)

private inductive Control (X : Type) {A B : Type} (Y : A → Type) (Z : B → Type) (C : Type)
  | seed : X → Control X Y Z C
  | body (a : A) : Y a → Control X Y Z C
  | feedback : A → Control X Y Z C
  | continuation (b : B) : Z b → Control X Y Z C
  | done : C → Control X Y Z C

private abbrev Core := Control seed.Control (fun a => (body a).Control) (fun b => (k b).Control) C

private def contView (b : B) (x : (k b).Control) : Core seed body k :=
  match (k b).machine.inspect x with
  | .inl c => .done c
  | .inr _ => .continuation b x

private def bodyView (a : A) (x : (body a).Control) : Core seed body k :=
  match (body a).machine.inspect x with
  | .inl (.inl b) => contView seed body k b (k b).entry
  | .inl (.inr a') => .feedback a'
  | .inr _ => .body a x

private def core : Machine Store (Core seed body k) C where
  inspect
    | .seed x => match seed.machine.inspect x with
      | .inl a => .inr (Round.pure (bodyView seed body k a (body a).entry))
      | .inr r => .inr (r.map .seed)
    | .body a x => match (body a).machine.inspect x with
      | .inl (.inl b) => .inr (Round.pure (contView seed body k b (k b).entry))
      | .inl (.inr a') => .inr (Round.pure (bodyView seed body k a' (body a').entry))
      | .inr r => .inr (r.map (bodyView seed body k a))
    | .feedback a => .inr (Round.pure (bodyView seed body k a (body a).entry))
    | .continuation b x => match (k b).machine.inspect x with
      | .inl c => .inl c
      | .inr r => .inr (r.map (contView seed body k b))
    | .done c => .inl c

private def afterView : (naturalityAfter seed body k).Control → Core seed body k
  | .inl (.inl x) => .seed x
  | .inl (.inr ⟨a, x⟩) => bodyView seed body k a x
  | .inr ⟨b, x⟩ => contView seed body k b x

private def afterRank : (naturalityAfter seed body k).Control → Nat
  | .inl (.inr ⟨a, x⟩) => match (body a).machine.inspect x with
      | .inl (.inl _) => 1
      | _ => 0
  | _ => 0

private def insideView : (naturalityInside seed body k).Control → Core seed body k
  | .inl x => .seed x
  | .inr ⟨a, .inl x⟩ => bodyView seed body k a x
  | .inr ⟨_, .inr ⟨.inl b, .inl x⟩⟩ => contView seed body k b x
  | .inr ⟨_, .inr ⟨.inl _, .inr ⟨c, ()⟩⟩⟩ => .done c
  | .inr ⟨_, .inr ⟨.inr a, .inl ()⟩⟩ => .feedback a
  | .inr ⟨_, .inr ⟨.inr _, .inr ⟨a, ()⟩⟩⟩ => .feedback a

private def insideRank : (naturalityInside seed body k).Control → Nat
  | .inr ⟨a, .inl x⟩ => match (body a).machine.inspect x with
      | .inl _ => 2
      | .inr _ => 0
  | .inr ⟨_, .inr ⟨.inl b, .inl x⟩⟩ => match (k b).machine.inspect x with
      | .inl _ => 1
      | .inr _ => 0
  | .inr ⟨_, .inr ⟨.inr _, .inl _⟩⟩ => 1
  | _ => 0

open Projection (round_map_map round_map_pure)

local macro "finishRound" : tactic =>
  `(tactic| (try simp only [round_map_pure, round_map_map, Function.comp_def, Sum.elim]) <;>
    (repeat (first | erw [round_map_pure] | erw [round_map_map])) <;> rfl)

local macro "unfoldScheduler" : tactic =>
  `(tactic| simp only [naturalityAfter, naturalityInside, naturalityBranch, Pointed.iterate, Pointed.bind,
    Pointed.map, Pointed.returning, Machine.iterateMachines, Machine.bind, Machine.indexed,
    Machine.feedback, Machine.returning, Sum.map, Sum.elim, id, round_map_map, round_map_pure,
    Function.comp_def])

private def after : Projection (naturalityAfter seed body k).machine (core seed body k) where
  view := afterView seed body k
  rank := afterRank seed body k
  classify := by
    intro state
    rcases state with (x | ⟨a, x⟩) | ⟨b, x⟩
    · left
      unfoldScheduler
      cases h : seed.machine.inspect x <;>
        simp [h, afterView, core] <;> finishRound
    · unfoldScheduler
      cases h : (body a).machine.inspect x with
      | inl result =>
        rcases result with b | a'
        · right
          refine ⟨.inr ⟨b, (k b).entry⟩, ?_, ?_, ?_⟩
          · rfl
          · simp [h, afterView, bodyView]
          · simp [h, afterRank]
        · left
          simp [h, afterView, bodyView, core] <;> finishRound
      | inr r =>
        left
        simp [h, afterView, bodyView, core] <;> finishRound
    · left
      unfoldScheduler
      cases h : (k b).machine.inspect x <;>
        simp [h, afterView, contView, core] <;> finishRound

private def inside : Projection (naturalityInside seed body k).machine (core seed body k) where
  view := insideView seed body k
  rank := insideRank seed body k
  classify := by
    intro state
    rcases state with x | ⟨a, x | ⟨b | a', tail⟩⟩
    · left
      unfoldScheduler
      cases h : seed.machine.inspect x <;>
        simp [h, insideView, core] <;> finishRound
    · unfoldScheduler
      cases h : (body a).machine.inspect x with
      | inl result =>
        rcases result with b | a'
        · right
          refine ⟨.inr ⟨a, .inr ⟨.inl b, .inl (k b).entry⟩⟩, ?_, ?_, ?_⟩
          · finishRound
          · simp [h, insideView, bodyView]
          · cases e : (k b).machine.inspect (k b).entry <;> simp [h, e, insideRank]
        · right
          refine ⟨.inr ⟨a, .inr ⟨.inr a', .inl ()⟩⟩, ?_, ?_, ?_⟩
          · finishRound
          · simp [h, insideView, bodyView]
          · simp [h, insideRank]
      | inr r =>
        left
        simp [h, insideView, bodyView, core] <;> finishRound
    · rcases tail with x | ⟨c, ⟨⟩⟩
      · unfoldScheduler
        cases h : (k b).machine.inspect x with
        | inl c =>
          right
          refine ⟨.inr ⟨a, .inr ⟨.inl b, .inr ⟨c, ()⟩⟩⟩, ?_, ?_, ?_⟩
          · finishRound
          · simp [h, insideView, contView]
          · simp [h, insideRank]
        | inr r =>
          left
          simp [h, insideView, contView, core] <;> finishRound
      · left
        rfl
    · rcases tail with ⟨⟩ | ⟨a'', ⟨⟩⟩
      · right
        refine ⟨.inr ⟨a, .inr ⟨.inr a', .inr ⟨a', ()⟩⟩⟩, ?_, rfl, Nat.zero_lt_one⟩
        unfoldScheduler
      · left
        unfoldScheduler
        simp [insideView, core] <;> finishRound

theorem compare : (naturalityAfter seed body k).MutuallySimulates (naturalityInside seed body k) :=
  Projection.compare (after seed body k) (inside seed body k) rfl

end Naturality

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback
