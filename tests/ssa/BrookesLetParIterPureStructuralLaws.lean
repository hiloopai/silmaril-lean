module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Thms
import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
import Silmaril.Semantics.Brookes.Divergence.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Regression

open Silmaril (coprod unit)
open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Regression (Γ β readOnceDerivation writeDerivation)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

private def valueDerivation :
    Parallel.Derivation Instr Γ β (.bv 0 : LetParIter.Tm Unit Instr 1) word :=
  .bv

private def identityDerivation :
    Parallel.Derivation Instr Γ β (.op .identity (.bv 0) : LetParIter.Tm Unit Instr 1) word :=
  .op .bv

example (input : Nat) :
    (lower (.par identityDerivation valueDerivation) PUnit.unit (PUnit.unit, input)).MutuallySimulates
      (lower (.pair identityDerivation valueDerivation) PUnit.unit (PUnit.unit, input)) :=
  lower_purePair identityDerivation valueDerivation (.op rfl .bv) .bv PUnit.unit (PUnit.unit, input)

private def initialWord :
    Parallel.Derivation Instr Γ (.snoc β unit) (.bv 1 : LetParIter.Tm Unit Instr 2) word :=
  .bv

example (input : Nat) :
    (lower (.par (.let₁ writeDerivation initialWord)
        (.let₁ readOnceDerivation LetParIter.Typing.newest)) PUnit.unit
      (PUnit.unit, input)).MutuallySimulates
      (lower (.let₂ (.par writeDerivation readOnceDerivation)
        (.pair (LetParIter.Typing.leftResult initialWord)
          (LetParIter.Typing.underBinder LetParIter.Typing.newest))) PUnit.unit (PUnit.unit, input)) :=
  lower_map writeDerivation readOnceDerivation initialWord LetParIter.Typing.newest
    .bv .bv PUnit.unit (PUnit.unit, input)

private abbrev caseCtx : BoundCtx SCType 2 := .snoc β (coprod unit unit)

private def selector :
    Parallel.Derivation Instr Γ caseCtx (.let₁ .unit (.bv 1) : LetParIter.Tm Unit Instr 2)
      (coprod unit unit) :=
  .let₁ .unit .bv

private def peer :
    Parallel.Derivation Instr Γ caseCtx
      (.op (.store false) (.bv 1) : LetParIter.Tm Unit Instr 2) unit :=
  .op .bv

private def reader (thread : Bool) :
    Parallel.Derivation Instr Γ (.snoc caseCtx unit)
      (.op (.load thread) .unit : LetParIter.Tm Unit Instr 3) word :=
  .op .unit

private def selectAndRead (input : Nat) (tag : Unit ⊕ Unit) :=
  lower (.case (h := LetParIter.hasCase) selector (reader true) (reader false))
    PUnit.unit ((PUnit.unit, input), tag)

private def caseWithPeer (input : Nat) (tag : Unit ⊕ Unit) :=
  lower (.par (.case (h := LetParIter.hasCase) selector (reader true) (reader false)) peer)
    PUnit.unit ((PUnit.unit, input), tag)

private def distributedCase (input : Nat) (tag : Unit ⊕ Unit) :=
  lower (.case (h := LetParIter.hasCase) selector
    (.par (reader true) (LetParIter.Typing.lift peer))
    (.par (reader false) (LetParIter.Typing.lift peer))) PUnit.unit ((PUnit.unit, input), tag)

private theorem caseWithPeer_compares (input : Nat) (tag : Unit ⊕ Unit) :
    (caseWithPeer input tag).MutuallySimulates (distributedCase input tag) :=
  lower_parCaseLeft selector (.let₁ .unit .bv) (reader true) (reader false) peer
    PUnit.unit ((PUnit.unit, input), tag)

-- The original peer can write before the scrutinee dispatches. The expanded
-- machine matches the write edge, including when it must first dispatch silently.
example (tag : Unit ⊕ Unit) :
    let q := distributedCase 1 tag
    ∃ done log, q.machine.Path (q.entry, state 0 none) log (done, state 1 none) ∧
      Machine.Path.visible log = [(state 0 none, state 1 none)] := by
  let branch := selectAndRead 1 tag
  let writer := lower peer PUnit.unit ((PUnit.unit, (1 : Nat)), tag)
  let p := caseWithPeer 1 tag
  have prepare : writer.machine.Steps writer.entry .silent (.inr ⟨(1 : Nat), none⟩) :=
    ⟨rfl, rfl⟩
  have write : writer.machine.Steps (.inr ⟨(1 : Nat), none⟩) (.visible (state 0 none, state 1 none))
      (.inr ⟨(1 : Nat), some ()⟩) :=
    ⟨⟨(1 : Nat), some ()⟩, ⟨some (), ⟨(), rfl, rfl⟩, rfl⟩, rfl⟩
  have pPrepare : p.machine.Steps p.entry .silent (branch.entry, .inr ⟨(1 : Nat), none⟩) :=
    Machine.parallel_steps_iff.mpr (.inr ⟨prepare, rfl⟩)
  have pWrite : p.machine.Steps (branch.entry, .inr ⟨(1 : Nat), none⟩)
      (.visible (state 0 none, state 1 none)) (branch.entry, .inr ⟨(1 : Nat), some ()⟩) :=
    Machine.parallel_steps_iff.mpr (.inr ⟨write, rfl⟩)
  obtain ⟨sim, _, related⟩ := (caseWithPeer_compares 1 tag).1
  obtain ⟨_, _, prepLog, prep, visPrep, ready, _⟩ := sim.step related pPrepare
    (show (Label.silent : Label Store).Realizes (state 0 none) (state 0 none) from rfl)
  obtain ⟨_, done, writeLog, written, visWrite, _, _⟩ := sim.step ready pWrite
    (show (Label.visible (state 0 none, state 1 none)).Realizes
      (state 0 none) (state 1 none) from rfl)
  refine ⟨done, prepLog ++ writeLog, prep.append written, ?_⟩
  calc
    Machine.Path.visible (prepLog ++ writeLog) =
        Machine.Path.visible prepLog ++ Machine.Path.visible writeLog :=
      Machine.Path.visible_append _ _
    _ = _ := by rw [visPrep, visWrite]; rfl

example (input : Nat) (tag : Unit ⊕ Unit) :
    let ρ := ((PUnit.unit, input), tag)
    (lower (.par peer (.case (h := LetParIter.hasCase) selector (reader true) (reader false)))
        PUnit.unit ρ).MutuallySimulates
      (lower (.case (h := LetParIter.hasCase) selector
        (.par (LetParIter.Typing.lift peer) (reader true))
        (.par (LetParIter.Typing.lift peer) (reader false))) PUnit.unit ρ) :=
  lower_parCaseRight selector (.let₁ .unit .bv) (reader true) (reader false) peer
    PUnit.unit ((PUnit.unit, input), tag)
