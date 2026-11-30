module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Thms

open Silmaril Isotope
open BrookesLetParIter BrookesLetParIter.Divergence
open LetIter.ProofRelevant.Semantics
open LetParIter
open Semantics.Brookes Semantics.Brookes.Divergence

private abbrev Γ : Ctx Unit SCType := .nil
private abbrev β : BoundCtx SCType 1 := .snoc .nil word
private abbrev γ : CtxDen Γ := PUnit.unit

private def image (_ : Fin 1) : LetParIter.Tm Unit Instr 1 := .op .identity (.bv 0)

private def identity : Parallel.Derivation Instr Γ β (image 0) word := .op .bv

private theorem image_pure (i : Fin 1) : Parallel.Pure (⊥ : Bool) (image i) := .op rfl .bv

private def images : Subst (Γ := Γ) β β image :=
  Fin.cases identity (fun i => Fin.elim0 i)

-- Each invocation rereads the captured word, including after feedback.
private def spin : Parallel.Derivation Instr Γ β
    (.iter rfl (.bv 0) (.inr LetParIter.hasCase (.bv 1)) : LetParIter.Tm Unit Instr 1) word :=
  .iter .bv (.inr .bv)

private def loop (x : Nat) := lower spin γ (PUnit.unit, x)

private def spinControl (x : Nat) : Nat → (loop x).Control
  | 0 => .inl ()
  | k + 1 => .inr ⟨x, if k % 2 = 0 then .inl () else .inr ⟨x, ()⟩⟩

private theorem spinStep (x k : Nat) : (loop x).machine.Steps (spinControl x k) .silent (spinControl x (k + 1)) := by
  cases k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k =>
      by_cases h : k % 2 = 0
      · have hn : (k + 1) % 2 ≠ 0 := by omega
        simp [spinControl, h, hn]
        exact ⟨⟨x, .inr ⟨x, ()⟩⟩, ⟨.inr ⟨x, ()⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
      · have hn : (k + 1) % 2 = 0 := by omega
        simp [spinControl, h, hn]
        exact ⟨⟨x, .inl ()⟩, ⟨rfl, rfl⟩, rfl⟩

private theorem spin_diverges (x : Nat) (s : Store) :
    (loop x).machine.SilentDivergence (loop x).entry s [] :=
  ⟨{ control := spinControl x
     store := fun _ => s
     label := fun _ => .silent
     starts := rfl
     initialStore := rfl
     steps := spinStep x
     realizes := fun _ => rfl }, 0, rfl, fun _ _ => rfl⟩

-- Re-evaluating the non-immediate identity image at each feedback invocation
-- preserves the actual infinite silent execution observation.
example (x : Nat) (s : Store) :
    let p := lower (Typing.bsubst images spin) γ (PUnit.unit, x)
    p.machine.SilentDivergence p.entry s [] := by
  obtain ⟨⟨_, y⟩, _, h⟩ := lower_bsubst_pure spin images image_pure γ (PUnit.unit, x)
  exact h.observations.2.2.2 s [] (spin_diverges y s)

private def loadAndWrite : LetParIter.Tm Unit Instr 1 :=
  .par (.iter rfl (.bv 0)
    (.inr LetParIter.hasCase (.let₁ (.op (.load true) .unit) (.bv 2))))
    (.op (.store false) (.bv 0))

private def captured : Parallel.Derivation Instr Γ β loadAndWrite (product word .unit) :=
  .par (.iter .bv (.inr (.let₁ (.op .unit) .bv))) (.op .bv)

-- An environment-uniform image proof alone is sufficient under feedback and
-- parallel, including the capture under the load's binder.
example (v : CtxDen Γ → BoundDen β → (i : Fin 1) → value (β.get i))
    (h : ∀ (free : CtxDen Γ) (bound : BoundDen β) (i : Fin 1),
      (lower (images i) free bound).MutuallySimulates
        (Lowered.returning (v free bound i))) (free : CtxDen Γ) (bound : BoundDen β) :
    (lower (Typing.bsubst images captured) free bound).MutuallySimulates
      (lower captured free (pullValue (v free bound))) :=
  lower_bsubst_pullValue captured images free bound (v free bound) (h free bound)

private def betaBody := Typing.underBinder (X := word) captured

-- The let-bound word is duplicated under an effectful feedback loop and its
-- parallel writer. Use both observation directions at the exact endpoints.
example (x : Nat) (s : Store) (prefixes : Trace Store → Prop) :
    let p := lower (.let₁ identity betaBody) γ (PUnit.unit, x)
    let q := lower (Typing.instantiate betaBody identity) γ (PUnit.unit, x)
    p.machine.Productive p.entry s prefixes ↔ q.machine.Productive q.entry s prefixes := by
  have obs := (lower_letBeta_pure identity betaBody (image_pure 0) γ (PUnit.unit, x)).observations
  exact ⟨obs.1.2.1 s prefixes, obs.2.2.1 s prefixes⟩
