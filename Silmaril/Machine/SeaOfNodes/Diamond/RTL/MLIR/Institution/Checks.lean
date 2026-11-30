module

import Silmaril.Machine.SeaOfNodes.Diamond.RTL.MLIR.Institution.Thms
import Silmaril.SSA.SeaOfNodes.Diamond.Symbolic.Thms

namespace Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution

open CategoryTheory
open Silmaril.Machine.Lir (Memory Word)
open Silmaril.Machine.RTL.SSA (Prog)
open Silmaril.SSA.SeaOfNodes.Diamond
open Silmaril.SSA.RVSDG.MLIR.Graph (toAssignment)
open Silmaril.SSA.RVSDG.MLIR.Graph.Op (simple)
open Silmaril.MLIR.Institution.Return (classic)
open Silmaril.Semantics.TranslationCeiling (ObservationRefines SoundOn)

-- The true edge returns an arithmetic result. The false edge returns the
-- second input. The predecessor table stores the false edge first.
private def addOnTrue : WordDiamond [[.value .predicate], [.value word]] where
  dataflow := .cons .slt (.cons (.arg .head) (.cons (.arg (.tail .head)) .nil))
    (.cons .add (.cons (.arg .head) (.cons (.arg (.tail .head)) .nil)) .nil)
  predicate := .output (0 : Fin 2) .head
  phi := ⟨⟨.onFalse⟩, fun
    | .first => .arg (.tail .head)
    | .second => .output (1 : Fin 2) .head⟩

example : transport.symbol (simple (Opcode.pure WordOp.add)) =
    includeWord.symbol (WordCode.binary .addi) := rfl

example : (transported addOnTrue (0 : Fin 1)).denote targetModel (toAssignment (entry (-2) 7)) = (5 : Word) := by
  rw [transported_denote, MLIR.denote_eq]
  rfl

example : (transported addOnTrue (0 : Fin 1)).denote targetModel (toAssignment (entry 7 (-2))) = (-2 : Word) := by
  rw [transported_denote, MLIR.denote_eq]
  rfl

example :
    ¬ (classic Bool).Sat target (Discrete.mk targetModel)
      ((classic Bool).Sen.map transport (call addOnTrue (-2) 7 5 false true)) := by
  rw [sent_call_holds]
  exact fun h => Bool.noConfusion h.2

private abbrev AddDiamond := WordDiamond [[.value .predicate], [.value word]]

private def rtlObservations (prog : Prog Reg) (i : Symbolic.Scenario RTL.model inputs Memory) :
    Set (Symbolic.Result RTL.model word Memory) :=
  {o | prog.oracle 0 [i.1.get .head, i.1.get (.tail .head)] i.2 [o.1] o.2}

private def lowering : SetRel AddDiamond (Prog Reg) := {pair | pair.2 = lower pair.1}

-- The related target is the emitted program. Both observations use the
-- same two input words and the same initial and final memory.
private theorem lowering_sound : SoundOn ⊤ (ObservationRefines (fun _ _ _ => True)
    (Symbolic.observations RTL.model (Symbolic.executions RTL.model)) rtlObservations) lowering := by
  rintro ⟨g, prog⟩ ⟨_, related⟩ ⟨valuation, initial⟩ _ ⟨returned, final⟩ ⟨runs, frame⟩
  change prog = lower g at related
  subst prog
  cases valuation with
  | cons x rest =>
    cases rest with
    | cons y rest =>
      cases rest
      have result := (MLIR.returns_iff_denote RTL.model g (entry x y) returned).mp runs
      exact (lower_returns_iff_mlir g x y initial final [returned]).mpr
        ⟨congrArg (fun w => [w]) result.symm, frame⟩

local instance : DecidableEq (sortValue RTL.model.value word) := inferInstanceAs (DecidableEq Word)

private theorem checked_rtl (x y returned : Word) (p : Projection)
    (h : Symbolic.check RTL.model addOnTrue p (entry x y) returned = true) (mem : Memory) :
    (lower addOnTrue).oracle 0 [x, y] mem [returned] mem := by
  have related : (addOnTrue, lower addOnTrue) ∈ (⊤ ⊓ lowering) := ⟨trivial, rfl⟩
  exact Symbolic.soundOn_transport lowering_sound related (entry x y, mem) trivial
    (Symbolic.checked h mem)

private theorem true_edge (mem : Memory) : (lower addOnTrue).oracle 0 [-2, 7] mem [5] mem :=
  checked_rtl (-2) 7 5 .onTrue (by decide) mem

private theorem false_edge (mem : Memory) : (lower addOnTrue).oracle 0 [7, -2] mem [-2] mem :=
  checked_rtl 7 (-2) (-2) .onFalse (by decide) mem

private theorem transported_true_edge (mem : Memory) : (classic Memory).Sat target (Discrete.mk targetModel)
    ((classic Memory).Sen.map transport (call addOnTrue (-2) 7 5 mem mem)) :=
  (rtl_returns_iff_sat addOnTrue (-2) 7 5 mem mem).mp (true_edge mem)

-- The guard rejects the other edge even if its return is correct on that edge.
private theorem wrong_edge :
    Symbolic.check RTL.model addOnTrue .onFalse (entry (-2) 7) (7 : Word) = false := by decide

-- The old signed_min return is stale for the arithmetic diamond's true edge.
private theorem stale_return :
    Symbolic.check RTL.model addOnTrue .onTrue (entry (-2) 7) (-2 : Word) = false := by decide

private theorem changed_state :
    (addOnTrue, (entry (-2) 7, false), ((5 : Word), true)) ∉ Symbolic.lowerBound RTL.model :=
  fun h => Bool.noConfusion (Symbolic.sound h).2

end Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution
