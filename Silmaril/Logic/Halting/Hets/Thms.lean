module

public import Silmaril.Logic.Halting.Hets.Defs
public import Silmaril.Logic.Halting.Theory.Connectives.Thms
import Silmaril.Proofs.Logic.Halting.Hets.Soundness

@[expose] public section

namespace Silmaril.Logic.Halting.Hets

open CategoryTheory Institution Institution.Examples
open Silmaril.Logic.CommonLogic

universe v
variable {P : Type} (C : Computation.{0, v} P)

theorem propositionalSound : (propositional C).Sound := by
  rintro φ ⟨proof⟩ M facts
  exact Proofs.Logic.Halting.Hets.proof_sound proof M facts (by simp)

theorem propositionalRepresents : (propositional C).Represents (propositionalModel C) C := by
  intro φ
  cases φ <;> rfl

theorem propositionalModels : propositionalModel C ∈ (PL.room P).modelsOf (propositional C).axioms :=
  Proofs.Logic.Halting.Hets.propositionalModels C

def propositionalWitnesses : (propositional C).RepresentsWitnesses C where
  prove p witness accepted := .fact (.halts p witness accepted)

theorem caslFOLSound : (caslFOL C).Sound := (propositionalSound C).map _

theorem caslFOLRepresents : (caslFOL C).Represents (caslFOLModel C) C :=
  (propositionalRepresents C).map

def caslFOLWitnesses : (caslFOL C).RepresentsWitnesses C := (propositionalWitnesses C).map _

theorem caslUFOLSound : (caslUFOL C).Sound := (propositionalSound C).map _

theorem caslUFOLRepresents : (caslUFOL C).Represents (caslUFOLModel C) C :=
  (propositionalRepresents C).map

def caslUFOLWitnesses : (caslUFOL C).RepresentsWitnesses C := (propositionalWitnesses C).map _

theorem modalSound : (modal C).Sound := (propositionalSound C).map _

theorem modalRepresents : (modal C).Represents (modalModel C) C := (propositionalRepresents C).map

def modalWitnesses : (modal C).RepresentsWitnesses C := (propositionalWitnesses C).map _

theorem commonLogicSound : (commonLogic C).Sound := (propositionalSound C).map _

theorem commonLogicRepresents : (commonLogic C).Represents (commonLogicModel C) C :=
  Proofs.Logic.Halting.Hets.commonLogicRepresents C (propositionalRepresents C)

def commonLogicWitnesses : (commonLogic C).RepresentsWitnesses C := (propositionalWitnesses C).map _

theorem caslFOLModels : caslFOLModel C ∈ (FOL.room (PLtoFOL.sig P)).modelsOf (caslFOL C).axioms :=
  Proofs.Logic.Halting.Hets.models_translated (caslFOLRepresents C)

theorem caslUFOLModels : caslUFOLModel C ∈ (UFOL.room (Unsorted.signature P)).modelsOf (caslUFOL C).axioms :=
  Proofs.Logic.Halting.Hets.models_translated (caslUFOLRepresents C)

theorem modalModels : modalModel C ∈ (Modal.institution.obj ⟨P⟩).modelsOf (modal C).axioms :=
  Proofs.Logic.Halting.Hets.models_translated (modalRepresents C)

theorem commonLogicModels :
    commonLogicModel C ∈ (Core.room (ManySorted.signature (PLtoFOL.sig P))).modelsOf (commonLogic C).axioms :=
  Proofs.Logic.Halting.Hets.models_translated (commonLogicRepresents C)

end Silmaril.Logic.Halting.Hets
