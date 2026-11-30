module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Thms
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Regression

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Regression

open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Regression (Γ β readOnceDerivation writeDerivation)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

/-- The exact association comparison includes arbitrary input stores and all
three observations. Both the write and the returning load are live branches. -/
theorem assoc_racing_load (input : Nat) :
    let p := lower (LetParIter.Typing.assoc (.par (.par writeDerivation readOnceDerivation) .unit))
      PUnit.unit (PUnit.unit, input)
    let q := lower (.par writeDerivation (.par readOnceDerivation .unit))
      PUnit.unit (PUnit.unit, input)
    p.machine.ObservationsLE p.entry q.machine q.entry ∧
      q.machine.ObservationsLE q.entry p.machine p.entry := by
  obtain ⟨⟨forward, rf, hf⟩, ⟨reverse, rr, hr⟩⟩ :=
    lower_assoc writeDerivation readOnceDerivation .unit PUnit.unit (PUnit.unit, input)
  exact ⟨forward.observationsLE hf, reverse.observationsLE hr⟩

private def loadDerivation :
    Parallel.Derivation Instr Γ β (.op (.load true) .unit : LetParIter.Tm Unit Instr 1) word :=
  .op .unit

private def reader := lower loadDerivation PUnit.unit (PUnit.unit, (0 : Nat))

def readerEta :=
  lower (.let₁ loadDerivation LetParIter.Typing.newest) PUnit.unit (PUnit.unit, (0 : Nat))

private theorem prepare : reader.machine.Steps reader.entry .silent (.inr ⟨(), none⟩) :=
  ⟨rfl, rfl⟩

private theorem load_step (cell : Nat) :
    reader.machine.Steps (.inr ⟨(), none⟩) (.visible (state cell none, state cell none))
      (.inr ⟨(), some cell⟩) :=
  ⟨⟨(), some cell⟩, ⟨some cell, ⟨cell, rfl, rfl⟩, rfl⟩, rfl⟩

/-- After the load setup at cell zero, the same related target control can
read any new cell supplied by the environment. The identity edge stays
visible, and the bound-variable return adds no visible edge. -/
theorem eta_matches_load_after_store_change :
    ∃ parked : readerEta.Control, ∀ cell : Nat,
      ∃ done log, readerEta.machine.Path (parked, state cell none) log (done, state cell none) ∧
        Machine.Path.visible log = [(state cell none, state cell none)] ∧
        readerEta.machine.inspect done = .inl cell := by
  obtain ⟨sim, rank, related⟩ :=
    (lower_letEta loadDerivation PUnit.unit (PUnit.unit, (0 : Nat))).2
  obtain ⟨_, parked, _, _, _, ready, _⟩ := sim.step related prepare
    (show (Label.silent : Label Store).Realizes (state 0 none) (state 0 none) from rfl)
  refine ⟨parked, fun cell => ?_⟩
  obtain ⟨_, _, loadLog, loadPath, visibleLoad, returned, _⟩ := sim.step ready (load_step cell)
    (show (Label.visible (state cell none, state cell none)).Realizes
      (state cell none) (state cell none) from rfl)
  have returnCell : reader.machine.inspect (.inr ⟨(), some cell⟩) = .inl cell := rfl
  obtain ⟨done, returnLog, returnPath, visibleReturn, result⟩ :=
    sim.returns returned returnCell (state cell none)
  refine ⟨done, loadLog ++ returnLog, loadPath.append returnPath, ?_, result⟩
  calc
    Machine.Path.visible (loadLog ++ returnLog) =
        Machine.Path.visible loadLog ++ Machine.Path.visible returnLog :=
      Machine.Path.visible_append _ _
    _ = _ := by rw [visibleLoad, visibleReturn]; rfl

end Silmaril.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Regression
