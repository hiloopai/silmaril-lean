module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Defs

/-! # Administrative phases of the canonical iteration laws -/

@[expose] public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw

open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

variable {A B : Type}

/-- A matched pair is either at the same return, runs the same round with
two control embeddings, or has one extra deterministic silent step on the
right. An extra step must land in a pair with rank zero. -/
inductive Phase {X Y : Type} (p : Machine Store X B) (q : Machine Store Y B)
    (rel : X → Y → Nat → Prop) (x : X) (y : Y) : Nat → Prop where
  | returned (b : B) (left : p.inspect x = .inl b) (right : q.inspect y = .inl b) :
      Phase p q rel x y 0
  | round {Z : Type} (r : Round Store Z) (l : Z → X) (r' : Z → Y)
      (left : p.inspect x = .inr (r.map l)) (right : q.inspect y = .inr (r.map r'))
      (next : ∀ z, ∃ n, rel (l z) (r' z) n) : Phase p q rel x y 0
  | dispatch (y' : Y) (right : q.inspect y = .inr (Round.pure y'))
      (next : rel x y' 0) : Phase p q rel x y 1

/-- Each matched pair has an inspection-level witness. The common round
preserves the label literally, including visible identity edges. -/
structure Phases {X Y : Type} (p : Machine Store X B) (q : Machine Store Y B) where
  rel : X → Y → Nat → Prop
  inspect : ∀ {x y n}, rel x y n → Phase p q rel x y n

def loop (seed : Lowered A) (body : A → Lowered (B ⊕ A)) : Lowered B :=
  ⟨_, .inl seed.entry,
    seed.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩

def bindLoop (seed : Lowered A) (body : A → Lowered (B ⊕ A)) : Lowered B :=
  seed.bind fun a => loop (.returning a) body

def unfoldLoop (seed : Lowered A) (body : A → Lowered (B ⊕ A)) : Lowered B :=
  seed.bind fun a => (body a).bind fun
    | .inl b => .returning b
    | .inr next => loop (.returning next) body

private theorem Round.map_map {X Y Z : Type} (r : Round Store X) (f : X → Y) (g : Y → Z) :
    (r.map f).map g = r.map (g ∘ f) := by
  cases r
  simp [Round.map]

private theorem Round.map_pure {X Y : Type} (x : X) (f : X → Y) :
    (Round.pure (Store := Store) x).map f = Round.pure (f x) := by
  simp [Round.map, Round.pure, eq_comm]

inductive BindRel (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    (loop seed body).Control → (bindLoop seed body).Control → Nat → Prop where
  | seed (x : seed.Control) : BindRel seed body (.inl x) (.inl x) 0
  | dispatch (a : A) :
      BindRel seed body (.inr ⟨a, (body a).entry⟩) (.inr ⟨a, .inl ()⟩) 1
  | body (saved a : A) (y : (body a).Control) :
      BindRel seed body (.inr ⟨a, y⟩) (.inr ⟨saved, .inr ⟨a, y⟩⟩) 0

set_option backward.isDefEq.respectTransparency false in
def bindPhases (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    Phases (loop seed body).machine (bindLoop seed body).machine where
  rel := BindRel seed body
  inspect := by
    intro x y n h
    cases h with
    | seed x =>
      cases hx : seed.machine.inspect x with
      | inl a =>
        apply Phase.round (Round.pure a) (fun a => .inr ⟨a, (body a).entry⟩)
          (fun a => .inr ⟨a, .inl ()⟩)
        · simp only [loop, Machine.iterateMachines, Machine.bind, hx, Round.map_pure]
        · simp only [bindLoop, Lowered.bind, Machine.bind, hx, Round.map_pure, loop, Lowered.returning]
        · intro a
          exact ⟨1, .dispatch a⟩
      | inr r =>
        exact .round r Sum.inl Sum.inl
          (by simp [loop, Machine.iterateMachines, Machine.bind, hx])
          (by simp [bindLoop, Lowered.bind, Machine.bind, hx]) (fun z => ⟨0, .seed z⟩)
    | dispatch a =>
      apply Phase.dispatch (.inr ⟨a, .inr ⟨a, (body a).entry⟩⟩)
      · simp [bindLoop, loop, Lowered.bind, Lowered.returning, Machine.iterateMachines,
          Machine.bind, Machine.indexed, Machine.returning, Round.map_pure]
      · exact .body a a _
    | body saved a y =>
      cases hy : (body a).machine.inspect y with
      | inl s =>
        cases s with
        | inl b =>
          exact .returned b (by simp [loop, Machine.iterateMachines, Machine.bind,
            Machine.feedback, hy]) (by simp [bindLoop, loop, Lowered.bind, Machine.indexed,
            Machine.iterateMachines, Machine.bind, Machine.feedback, hy])
        | inr next =>
          apply Phase.round (Round.pure next) (fun a => .inr ⟨a, (body a).entry⟩)
            (fun a => .inr ⟨saved, .inr ⟨a, (body a).entry⟩⟩)
          · simp [loop, Machine.iterateMachines, Machine.bind, Machine.feedback, hy,
              Round.map_pure]
          · simp [bindLoop, loop, Lowered.bind, Machine.indexed, Machine.iterateMachines,
              Machine.bind, Machine.feedback, hy, Round.map_pure]
          · intro a
            exact ⟨0, .body saved a _⟩
      | inr r =>
        apply Phase.round r (fun z => .inr ⟨a, z⟩) (fun z => .inr ⟨saved, .inr ⟨a, z⟩⟩)
        · simp [loop, Machine.iterateMachines, Machine.bind, Machine.feedback, hy,
            Round.map_map, Function.comp_def]
        · simp [bindLoop, loop, Lowered.bind, Machine.indexed, Machine.iterateMachines,
            Machine.bind, Machine.feedback, hy, Round.map_map, Function.comp_def]
        · intro z
          exact ⟨0, .body saved a z⟩

theorem bindPhases_entry (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    (bindPhases seed body).rel (loop seed body).entry (bindLoop seed body).entry 0 :=
  BindRel.seed seed.entry

inductive FixpointRel (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    (loop seed body).Control → (unfoldLoop seed body).Control → Nat → Prop where
  | seed (x : seed.Control) : FixpointRel seed body (.inl x) (.inl x) 0
  | first (a : A) (y : (body a).Control) :
      FixpointRel seed body (.inr ⟨a, y⟩) (.inr ⟨a, .inl y⟩)
        (match (body a).machine.inspect y with | .inl (.inl _) => 1 | _ => 0)
  | exit (a : A) (y : (body a).Control) (b : B) (h : (body a).machine.inspect y = .inl (.inl b)) :
      FixpointRel seed body (.inr ⟨a, y⟩) (.inr ⟨a, .inr ⟨.inl b, ()⟩⟩) 0
  | dispatch (saved a : A) :
      FixpointRel seed body (.inr ⟨a, (body a).entry⟩)
        (.inr ⟨saved, .inr ⟨.inr a, .inl ()⟩⟩) 1
  | later (saved first a : A) (y : (body a).Control) :
      FixpointRel seed body (.inr ⟨a, y⟩)
        (.inr ⟨saved, .inr ⟨.inr first, .inr ⟨a, y⟩⟩⟩) 0

set_option backward.isDefEq.respectTransparency false in
def fixpointPhases (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    Phases (loop seed body).machine (unfoldLoop seed body).machine where
  rel := FixpointRel seed body
  inspect := by
    intro x y n h
    cases h with
    | seed x =>
      cases hx : seed.machine.inspect x with
      | inl a =>
        apply Phase.round (Round.pure a) (fun a => .inr ⟨a, (body a).entry⟩)
          (fun a => .inr ⟨a, .inl (body a).entry⟩)
        · simp [loop, Machine.iterateMachines, Machine.bind, hx, Round.map_pure]
        · simp [unfoldLoop, Lowered.bind, Machine.bind, hx, Round.map_pure]
        · intro a
          exact ⟨_, .first a _⟩
      | inr r =>
        exact .round r Sum.inl Sum.inl
          (by simp [loop, Machine.iterateMachines, Machine.bind, hx])
          (by simp [unfoldLoop, Lowered.bind, Machine.bind, hx]) (fun z => ⟨0, .seed z⟩)
    | first a y =>
      cases hy : (body a).machine.inspect y with
      | inl s =>
        cases s with
        | inl b =>
          apply Phase.dispatch (.inr ⟨a, .inr ⟨.inl b, ()⟩⟩)
          · simp [unfoldLoop, Lowered.bind, Machine.bind, Machine.indexed, hy,
              Lowered.returning, Round.map_pure]
          · exact .exit a y b hy
        | inr next =>
          apply Phase.round (Round.pure next) (fun a => .inr ⟨a, (body a).entry⟩)
            (fun next => .inr ⟨a, .inr ⟨.inr next, .inl ()⟩⟩)
          · simp [loop, Machine.iterateMachines, Machine.bind, Machine.feedback, hy,
              Round.map_pure]
          · simp [unfoldLoop, loop, Lowered.bind, Lowered.returning, Machine.bind,
              Machine.indexed, hy, Round.map_pure]
          · intro next
            exact ⟨1, .dispatch a next⟩
      | inr r =>
        apply Phase.round r (fun z => .inr ⟨a, z⟩) (fun z => .inr ⟨a, .inl z⟩)
        · simp [loop, Machine.iterateMachines, Machine.bind, Machine.feedback, hy,
            Round.map_map, Function.comp_def]
        · simp [unfoldLoop, Lowered.bind, Machine.bind, Machine.indexed, hy, Round.map_map,
            Function.comp_def]
        · intro z
          exact ⟨_, .first a z⟩
    | exit a y b hy =>
      exact .returned b (by simp [loop, Machine.iterateMachines, Machine.bind, Machine.feedback, hy])
        (by simp [unfoldLoop, Lowered.bind, Lowered.returning, Machine.bind, Machine.indexed,
          Machine.returning])
    | dispatch saved a =>
      apply Phase.dispatch (.inr ⟨saved, .inr ⟨.inr a, .inr ⟨a, (body a).entry⟩⟩⟩)
      · simp [unfoldLoop, loop, Lowered.bind, Lowered.returning, Machine.iterateMachines,
          Machine.bind, Machine.indexed, Machine.returning, Round.map_pure]
      · exact .later saved a a _
    | later saved first a y =>
      cases hy : (body a).machine.inspect y with
      | inl s =>
        cases s with
        | inl b =>
          exact .returned b (by simp [loop, Machine.iterateMachines, Machine.bind,
            Machine.feedback, hy]) (by simp [unfoldLoop, loop, Lowered.bind, Machine.indexed,
            Machine.iterateMachines, Machine.bind, Machine.feedback, hy])
        | inr next =>
          apply Phase.round (Round.pure next) (fun a => .inr ⟨a, (body a).entry⟩)
            (fun a => .inr ⟨saved, .inr ⟨.inr first, .inr ⟨a, (body a).entry⟩⟩⟩)
          · simp [loop, Machine.iterateMachines, Machine.bind, Machine.feedback, hy,
              Round.map_pure]
          · simp [unfoldLoop, loop, Lowered.bind, Machine.indexed, Machine.iterateMachines,
              Machine.bind, Machine.feedback, hy, Round.map_pure]
          · intro a
            exact ⟨0, .later saved first a _⟩
      | inr r =>
        apply Phase.round r (fun z => .inr ⟨a, z⟩)
          (fun z => .inr ⟨saved, .inr ⟨.inr first, .inr ⟨a, z⟩⟩⟩)
        · simp [loop, Machine.iterateMachines, Machine.bind, Machine.feedback, hy,
            Round.map_map, Function.comp_def]
        · simp [unfoldLoop, loop, Lowered.bind, Machine.indexed, Machine.iterateMachines,
            Machine.bind, Machine.feedback, hy, Round.map_map, Function.comp_def]
        · intro z
          exact ⟨0, .later saved first a z⟩

theorem fixpointPhases_entry (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    (fixpointPhases seed body).rel (loop seed body).entry (unfoldLoop seed body).entry 0 :=
  FixpointRel.seed seed.entry

section Typed

open Silmaril.Isotope
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter.Typing
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
  {A₀ B₀ : SCType}
  (da : Parallel.Derivation Instr Γ β a A₀)
  (db : Parallel.Derivation Instr Γ (.snoc β A₀) b (coprod B₀ A₀))
  (γ : CtxDen Γ) (ρ : BoundDen β)

theorem lower_bound_eq
    (transport : ∀ saved current : value A₀,
      lower (underBinder (X := A₀) db) γ ((ρ, saved), current) = lower db γ (ρ, current)) :
    lower (bound da db) γ ρ = bindLoop (lower da γ ρ) (fun current => lower db γ (ρ, current)) := by
  simp only [bound, lower, newest, bindLoop, loop]
  congr 1
  funext saved
  change
    loop (.returning saved) (fun x => lower (underBinder (X := A₀) db) γ ((ρ, saved), x)) =
      loop (.returning saved) (fun x => lower db γ (ρ, x))
  exact congrArg (loop (.returning saved)) (funext (transport saved))

theorem lower_unfolded_eq
    (transport : ∀ saved first current : value A₀,
      lower (underBinder (X := A₀) (underBinder (X := A₀) db)) γ (((ρ, saved), first), current) =
        lower db γ (ρ, current)) :
    lower (unfolded da db) γ ρ =
      unfoldLoop (lower da γ ρ) (fun current => lower db γ (ρ, current)) := by
  simp only [unfolded, lower, newest, unfoldLoop, loop]
  congr 1
  funext saved
  congr 1
  funext result
  cases result with
  | inl _ => rfl
  | inr first =>
    change
      loop (.returning first)
          (fun x => lower (underBinder (X := A₀) (underBinder (X := A₀) db)) γ (((ρ, saved), first), x)) =
        loop (.returning first) (fun x => lower db γ (ρ, x))
    exact congrArg (loop (.returning first)) (funext (transport saved first))

end Typed

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw
