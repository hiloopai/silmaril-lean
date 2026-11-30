module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Thms
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs

/-! # A typed iteration fixpoint instance with mutex interference -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Generators

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Parallel
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

abbrev Γ : Ctx Unit SCType := .nil
abbrev β : BoundCtx SCType 1 := .snoc .nil word
abbrev unitTy : SCType := .unit

abbrev D {n : Nat} (δ : BoundCtx SCType n) := Parallel.Derivation (tier := .iter) Instr Γ δ

/-- Read the cell and write the read value back before entering the loop. -/
def seed : D β (.let₁ (.op (.load false) .unit) (.op (.store false) (.bv 0))) unitTy :=
  .let₁ (.op .unit) (.op .bv)

/-- The body ignores its input. Each invocation acquires and releases the
mutex, then takes the continue summand. -/
def body {n : Nat} {δ : BoundCtx SCType n} :
    D δ (.let₁ (.op (.acquire false) .unit)
      (.inr (Parallel.Tier.iterHasCase rfl) (.op (.release false) .unit))) (coprod unitTy unitTy) :=
  .let₁ (.op .unit) (.inr (.op .unit))

def folded := Parallel.Derivation.iter (h := rfl) seed body

def unfolded := Parallel.Derivation.let₁ seed
  (.case (h := Parallel.Tier.iterHasCase rfl) body LetParIter.Typing.newest
    (.iter (h := rfl) LetParIter.Typing.newest
      (LetParIter.Typing.underBinder (LetParIter.Typing.underBinder body))))

def writer : D β (.let₁ (.op (.store true) (.bv 0)) (.op (.release true) .unit)) unitTy :=
  .let₁ (.op .bv) (.op .unit)

theorem iterFixpoint_generated : LetParIter.Equiv (⊥ : Bool) Γ folded unfolded :=
  .iterFixpoint seed body

theorem iterFixpoint_writer_generated :
    LetParIter.Equiv (⊥ : Bool) Γ (.par folded writer) (.par unfolded writer) :=
  .par iterFixpoint_generated (.refl writer)

abbrev SeedControl := Option Nat ⊕ (Σ _ : Nat, Option Unit)
abbrev BodyControl := Option Unit ⊕ Option Unit

def seedMachine : Machine Store SeedControl Unit :=
  (Machine.once (instruction (.load false) ())).bind
    (Machine.indexed fun x => Machine.once (instruction (.store false) x))
    (fun x => ⟨x, none⟩)

def bodyMachine : Machine Store BodyControl Unit :=
  (Machine.once (instruction (.acquire false) ())).bind
    (Machine.once (instruction (.release false) ())) (fun _ => none)

def roundMachine (_ : Unit) : Machine Store BodyControl (Unit ⊕ Unit) where
  inspect x := (bodyMachine.inspect x).map Sum.inr id

def bodyEntry (_ : Unit) : BodyControl := .inl none

abbrev FoldedControl := SeedControl ⊕ (Σ _ : Unit, BodyControl)
abbrev UnfoldedControl := SeedControl ⊕ (BodyControl ⊕ (Σ _ : Unit, BodyControl))

def foldedMachine : Machine Store FoldedControl Unit :=
  evalIterMachines (A := unitTy) (B := unitTy) seedMachine roundMachine bodyEntry

/-- Run the first body outside feedback. The scrutinee always returns the
right summand. The inner iteration reads its variable seed directly from
that binder, so the case dispatch enters feedback at that value. -/
def unfoldedMachine : Machine Store UnfoldedControl Unit :=
  seedMachine.bind (bodyMachine.bind (Machine.feedback roundMachine bodyEntry)
    (fun x => ⟨x, bodyEntry x⟩)) (fun _ => .inl (bodyEntry ()))

def writerMachine (x : Nat) : Machine Store BodyControl Unit :=
  (Machine.once (instruction (.store true) x)).bind
    (Machine.once (instruction (.release true) ())) (fun _ => none)

set_option backward.isDefEq.respectTransparency false in
private theorem seed_completed (input : Nat) :
    seedMachine.completed (.inl none) =
      LetParIter.denote (ε := Bool) pairing seed PUnit.unit (PUnit.unit, input) := by
  rw [seedMachine, Machine.completed_bind, Machine.completed_once, instruction_completed]
  change (eval (.load false) ()).bind _ =
    ((Behavior.ret ()).bind (eval (.load false))).bind _
  rw [Behavior.ret_bind]
  congr 1
  funext x
  rw [Machine.completed_indexed, Machine.completed_once, instruction_completed]
  exact (Behavior.ret_bind x (eval (.store false))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem body_completed :
    bodyMachine.completed (.inl none) =
      (eval (.acquire false) ()).bind (fun _ => eval (.release false) ()) := by
  rw [bodyMachine, Machine.completed_bind, Machine.completed_once, instruction_completed]
  simp only [Machine.completed_once]
  rw [show (instruction (.release false) ()).completed = eval (.release false) () from
    instruction_completed (.release false) ()]

private theorem round_completed (x : Unit) :
    (roundMachine x).completed (bodyEntry x) =
      (bodyMachine.completed (.inl none)).mapResult (Sum.inr (α := Unit)) := by
  have finishes (c : BodyControl) (w : Trace Store) (a : Unit ⊕ Unit) :
      (roundMachine x).Finishes c w a ↔ ∃ u, bodyMachine.Finishes c w u ∧ Sum.inr u = a := by
    constructor
    · intro h
      induction h with
      | @done c a h s =>
        cases hc : bodyMachine.inspect c with
        | inl u =>
          have eq : Sum.inr u = a := by simpa [roundMachine, hc] using h
          exact ⟨u, .done hc s, eq⟩
        | inr r => simp [roundMachine, hc] at h
      | @step c _ _ _ _ _ _ h ht _ ih =>
        obtain ⟨u, hu, rfl⟩ := ih
        refine ⟨u, .step ?_ ht hu, rfl⟩
        cases hc : bodyMachine.inspect c with
        | inl _ => simp [Machine.Steps, roundMachine, hc] at h
        | inr _ => simpa [Machine.Steps, roundMachine, hc] using h
    · rintro ⟨u, hu, rfl⟩
      induction hu with
      | done h s => exact .done (by simp [roundMachine, h]) s
      | @step c _ _ _ _ _ _ h ht _ ih =>
        refine .step ?_ ht ih
        cases hc : bodyMachine.inspect c with
        | inl _ => simp [Machine.Steps, hc] at h
        | inr _ => simpa [Machine.Steps, roundMachine, hc] using h
  apply Behavior.ext
  intro w a
  change (∃ source, (source ≠ [] ∧ (roundMachine x).Finishes (bodyEntry x) source a) ∧ Reduces source w) ↔
    ∃ u, (∃ source, (source ≠ [] ∧ bodyMachine.Finishes (.inl none) source u) ∧ Reduces source w) ∧ Sum.inr u = a
  constructor
  · rintro ⟨source, ⟨hne, h⟩, closed⟩
    obtain ⟨u, hu, rfl⟩ := (finishes _ _ _).mp h
    exact ⟨u, ⟨source, ⟨hne, hu⟩, closed⟩, rfl⟩
  · rintro ⟨u, ⟨source, ⟨hne, h⟩, closed⟩, rfl⟩
    exact ⟨source, ⟨hne, (finishes _ _ _).mpr ⟨u, h, rfl⟩⟩, closed⟩

set_option backward.isDefEq.respectTransparency false in
private theorem denote_body {n : Nat} {δ : BoundCtx SCType n} (ρ : BoundDen δ) :
    LetParIter.denote (ε := Bool) pairing body PUnit.unit ρ =
      (bodyMachine.completed (.inl none)).mapResult (Sum.inr (α := Unit)) := by
  rw [body_completed, Behavior.mapResult_eq_bind]
  change ((Behavior.ret ()).bind (eval (.acquire false))).bind
    (fun _ => ((Behavior.ret ()).bind (eval (.release false))).bind
      (fun u => Behavior.ret (Sum.inr (α := Unit) u))) = _
  rw [Behavior.ret_bind, Behavior.ret_bind, Behavior.bind_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem folded_agrees (input : Nat) :
    foldedMachine.completed (.inl (.inl none)) =
      LetParIter.denote (ε := Bool) pairing folded PUnit.unit (PUnit.unit, input) := by
  apply completed_denote_iterMachines seed body
  · exact seed_completed input
  · intro x
    rw [round_completed, denote_body]

set_option backward.isDefEq.respectTransparency false in
theorem unfolded_agrees (input : Nat) :
    unfoldedMachine.completed (.inl (.inl none)) =
      LetParIter.denote (ε := Bool) pairing unfolded PUnit.unit (PUnit.unit, input) := by
  rw [unfoldedMachine, Machine.completed_bind, seed_completed]
  change (LetParIter.denote (ε := Bool) pairing seed _ _).bind _ =
    (LetParIter.denote (ε := Bool) pairing seed _ _).bind _
  congr 1
  funext u
  cases u
  rw [Machine.completed_bind]
  change _ = (LetParIter.denote (ε := Bool) pairing body _ _).bind _
  rw [denote_body, Behavior.bind_mapResult]
  congr 1
  funext x
  rw [Machine.completed_feedback]
  change _ = (Behavior.ret x).bind (Behavior.iterate _)
  rw [Behavior.ret_bind]
  congr 2
  funext a
  change _ = (LetParIter.denote (ε := Bool) pairing
    (LetParIter.Typing.underBinder (LetParIter.Typing.underBinder body)) _ _).bind Behavior.ret
  rw [Behavior.bind_ret, round_completed]
  exact (denote_body _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem writer_completed (input : Nat) :
    (writerMachine input).completed (.inl none) =
      LetParIter.denote (ε := Bool) pairing writer PUnit.unit (PUnit.unit, input) := by
  rw [writerMachine, Machine.completed_bind, Machine.completed_once, instruction_completed]
  simp only [Machine.completed_once]
  rw [show (instruction (.release true) ()).completed = eval (.release true) () from
    instruction_completed (.release true) ()]
  change _ = ((Behavior.ret input).bind (eval (.store true))).bind
    (fun _ => (Behavior.ret ()).bind (eval (.release true)))
  rw [Behavior.ret_bind, Behavior.ret_bind]

theorem writer_par_agrees (input : Nat) :
    ((foldedMachine.parallel (writerMachine input)).completed (.inl (.inl none), .inl none) =
      LetParIter.denote (ε := Bool) pairing (.par folded writer) PUnit.unit (PUnit.unit, input)) ∧
    ((unfoldedMachine.parallel (writerMachine input)).completed (.inl (.inl none), .inl none) =
      LetParIter.denote (ε := Bool) pairing (.par unfolded writer) PUnit.unit (PUnit.unit, input)) :=
  ⟨completed_denote_par folded writer _ _ _ _ _ _ (folded_agrees input) (writer_completed input),
    completed_denote_par unfolded writer _ _ _ _ _ _ (unfolded_agrees input) (writer_completed input)⟩

set_option backward.isDefEq.respectTransparency false in
theorem sameCompleted :
    foldedMachine.completed (.inl (.inl none)) = unfoldedMachine.completed (.inl (.inl none)) := by
  change (seedMachine.iterateMachines roundMachine bodyEntry).completed (.inl (.inl none)) = _
  rw [Machine.completed_iterateMachines, unfoldedMachine, Machine.completed_bind]
  congr 1
  funext a
  cases a
  rw [Machine.completed_bind]
  conv_lhs => rw [← Behavior.iterate_unfold]
  simp only [Behavior.unfoldLoop]
  rw [round_completed (), Behavior.bind_mapResult]
  congr 1
  funext x
  exact (Machine.completed_feedback _ _ x).symm

end Silmaril.Isotope.BrookesLetParIter.Divergence.Generators
