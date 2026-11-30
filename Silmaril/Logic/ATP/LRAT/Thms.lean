module

public import Silmaril.Logic.ATP.Thms
public import Silmaril.Logic.Consequence.Gentzen.Clausal.Dimacs.Thms

@[expose] public section

namespace Silmaril.Logic.ATP.LRAT

open Silmaril.Consequence.Gentzen
open Clausal

universe u v

/-- Replay the existing LRAT certificate against the actual DIMACS CNF. -/
def checker : SoundChecker SAT.CNF.Unsat (fun _ => List SAT.LRAT.Step) :=
  ⟨SAT.LRAT.check, SAT.LRAT.check_sound⟩

/-- Encode signed clauses to DIMACS using a numbering coherent on the finite
support of each input. All source models induce satisfying DIMACS assignments
when they satisfy the clauses. -/
def dimacsReduction {Atom : Type u} {Model : Type v} (interpret : Model → Atom → Prop)
    (number : Atom → Nat) :
    SoundReduction (fun F : {F : Clauses Atom // Coherent number F} =>
      CnfUnsat (signedSat interpret) F.val) SAT.CNF.Unsat :=
  SoundReduction.ofFunction (fun F => encode number F.val)
    (fun F => cnfUnsat_of_encode (signedSat_negSound interpret) F.property)

end Silmaril.Logic.ATP.LRAT
