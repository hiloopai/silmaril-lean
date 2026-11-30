module

import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Denotation.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Petri.Thms
import Silmaril.SSA.RVSDG.NestedTheta.Petri.Replay.Defs

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (Val ValueSort dataPorts)
open SeaOfNodes.Diamond.SCCP (Fact)
open SeaOfNodes.Loop.MLIR.CF (Op model evalOp)
open SeaOfNodes.Loop.SCCP (BankDecidableEq)
open SeaOfNodes.MLIR (Word)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Tail.Diamond.MLIR.CF (siteFrame)
open RVSDG (Port Tuple)
open RVSDG.NestedTheta (Graph)
open RVSDG.NestedTheta.Petri (Finishes GraphMarking Step result)
open RVSDG.NestedTheta.Petri.Replay (successors)
open Relation (ReflTransGen)
open SCCP.Dispatch.DeleteRoute.Bypass.Numbered (EntryGuard.Target EntryGuard.compile EntryGuard.index
  EntryGuard.selector)
open Blocks (Bank)
open Silmaril.MLIR.Arith (Env Width)

private def i8 : Width := ⟨8, by decide⟩
private def i16 : Width := ⟨16, by decide⟩
private abbrev regs : List (ValueSort Width) := [.predicate, .predicate, .data i8, .data i16]
private def byte : Port (dataPorts regs) (.value (.data i8)) := .tail (.tail .head)
private def half : Port (dataPorts regs) (.value (.data i16)) := .tail (.tail (.tail .head))

private def program : Program Op regs (.data i16) where
  preheader := []
  header := []
  again := .head
  select := .tail .head
  result := half
  feedback side :=
    let stop : Quad Op regs := ⟨_, _, .head, .ult i8, .cons byte (.cons byte .nil)⟩
    let updateByte : Quad Op regs := ⟨_, _, byte, .arithmetic (.constant (if side then 3 else 4 : Word i8)), .nil⟩
    let updateHalf : Quad Op regs := ⟨_, _, half, .arithmetic (.constant (if side then 19 else 33 : Word i16)), .nil⟩
    if side then [stop, updateByte, updateHalf] else [stop, updateHalf, updateByte]

private def bank (again side : Bool) (low : Word i8) (high : Word i16) : Bank (regs := regs) model :=
  .cons ⟨again⟩ (.cons ⟨side⟩ (.cons low (.cons high .nil)))

private def input (side : Bool) := bank true side 2 11
private def rows : Rows program := (readRows program).get rfl

example : rows.occurrence (.feedback true) ≠ rows.occurrence (.feedback false) :=
  fun same => Bool.noConfusion (Incoming.feedback.inj (rows.occurrence_injective same))

example : sourceBlock .entry = 0 ∧ sourceBlock (.feedback true) = 3 ∧ sourceBlock (.feedback false) = 4 :=
  ⟨rfl, rfl, rfl⟩

-- Recovered full header banks retain the predicates, byte and halfword in order.
example (side : Bool) : rows.frame .entry (encodeValues (input side)) = siteFrame 1 (input side) := rfl

example : rows.frame (.feedback true) ((encodeValues (input true)).append (encodeValues (input true))) =
    siteFrame 1 (bank false true 3 19) := rows.feedback_bank true _ _

example : rows.frame (.feedback false) ((encodeValues (input false)).append (encodeValues (input false))) =
    siteFrame 1 (bank false false 4 33) := rows.feedback_bank false _ _

private def runCF (side : Bool) (fuel : Nat) : Option (Env [i16]) :=
  (lower program).run evalOp fuel (encodeValues (input side))

example : runCF true 6 = some (.cons (19 : Word i16) .nil) := rfl
example : runCF false 6 = some (.cons (33 : Word i16) .nil) := rfl

private def runPhi (side : Bool) (fuel : Nat) : Option (Env [i16]) :=
  rows.run (encodeValues (input side)) fuel

private theorem trueRoute :
    runPhi true 6 = some (.cons (19 : Word i16) .nil) ∧
      (Numbered.lower program).run (Join.model model) 1 (input true) =
        some (.cons (19 : Word i16) .nil) := ⟨rfl, rfl⟩

private theorem falseRoute :
    runPhi false 6 = some (.cons (33 : Word i16) .nil) ∧
      (Numbered.lower program).run (Join.model model) 1 (input false) =
        some (.cons (33 : Word i16) .nil) := ⟨rfl, rfl⟩

private theorem numberedZero (side : Bool) :
    (Numbered.lower program).run (Join.model model) 0 (input side) = none := rfl

example (side : Bool) : runPhi side 0 = none ∧ runCF side 0 = none := ⟨rfl, rfl⟩

-- Five visits reach the return block with no remaining fuel to execute it.
example (side : Bool) : runPhi side 5 = none ∧ runCF side 5 = none := by
  cases side <;> exact ⟨rfl, rfl⟩

example (side : Bool) (fuel : Nat) : runPhi side fuel = runCF side fuel :=
  rows.run_eq _ fuel

private theorem terminatingDenotation (side : Bool) :
    (if side then 19 else 33 : Word i16) ∈ program.denote model (input side) := by
  apply (mem_denote_iff_numbered (p := program) _ _).mpr
  cases side
  · exact ⟨1, falseRoute.2⟩
  · exact ⟨1, trueRoute.2⟩

-- Four native visits and five Φ visits both exhaust their budgets before the return.
example (side : Bool) :
    program.source.runFrom model 4 0 (input side) = none ∧ runPhi side 5 = none ∧
      program.source.runFrom model 5 0 (input side) = some (if side then 19 else 33 : Word i16) ∧
      program.denote model (input side) = Part.some (if side then 19 else 33 : Word i16) := by
  cases side <;> exact ⟨rfl, rfl, rfl, Part.eq_some_iff.mpr (terminatingDenotation _)⟩

example (side : Bool) :
    ∃ recovered, readRows program = some recovered ∧
      ∃ fuel, recovered.run (encodeValues (input side)) fuel =
        some (.cons (if side then 19 else 33 : Word i16) .nil) :=
  (mem_denote_iff_readRows _ _).mp (terminatingDenotation side)

private def loopingProgram : Program Op regs (.data i16) :=
  { program with feedback := fun _ => [] }

-- The selected feedback sends the unchanged bank back to the header indefinitely.
private theorem loopingDenotation (side : Bool) :
    loopingProgram.denote model (input side) = Part.none := by
  apply loopingProgram.denote_eq_none_of_backedge_invariant model (input side) (· = input side) rfl
  rintro _ rfl
  exact ⟨side, input side, rfl, rfl⟩

example (side : Bool) (fuel : Nat) : loopingProgram.source.runFrom model fuel 0 (input side) = none :=
  (loopingProgram.denote_eq_none_iff model _).mp (loopingDenotation side) fuel

-- Substitute the other edge's packet at the common header in the same run.
private def resume (side : Bool) : Option (Env [i16]) :=
  let entry := encodeValues (input true)
  (lower program).runFrom evalOp 2 entry (rows.frame (.feedback side) (entry.append entry))

private theorem resumeTrue : resume true = some (.cons (19 : Word i16) .nil) := rfl
private theorem resumeFalse : resume false = some (.cons (33 : Word i16) .nil) := rfl

example : resume true ≠ resume false := by
  rw [resumeTrue, resumeFalse]
  intro equal
  have words := congrArg (fun env : Env [i16] => env.get .here) (Option.some.inj equal)
  exact (by decide : (19 : Word i16) ≠ 33) words

private def colourEq : (t : SeaOfNodes.Diamond.Ty Width) → DecidableEq (Val Word t)
  | .value .predicate => inferInstanceAs (DecidableEq (ULift Bool))
  | .value (.data width) => inferInstanceAs (DecidableEq (Word width))
  | .state empty => nomatch empty
  | .control count => inferInstanceAs (DecidableEq (ULift (Fin count)))

private instance : BankDecidableEq Word (dataPorts regs) where
  atPort i := colourEq (dataPorts regs)[i]

private def facts : Tuple (Fact Word) (dataPorts regs) :=
  .cons .overdefined (.cons (.constant ⟨true⟩) (.cons .overdefined (.cons .overdefined .nil)))

private def linked : EntryGuard.Target regs i16 := (EntryGuard.compile program facts).toOption.get rfl

private theorem compiled : EntryGuard.compile program facts = .ok linked := rfl

private abbrev runtime := Join.model model

private theorem linkedSelector (side : Bool) :
    (((EntryGuard.selector facts).2.toGraph.run runtime (input side)).get .head).down =
      EntryGuard.index side := by
  cases side <;> rfl

private abbrev ResultPacket := Tuple (Val Word) [.value (.data i16)]
private abbrev FixtureGraph (sigs : List (List (SeaOfNodes.Diamond.Ty Width))) :=
  Graph (Join.Opcode Op) (dataPorts regs) [] sigs [.value (.data i16)]

variable {sigs : List (List (SeaOfNodes.Diamond.Ty Width))}

/-- Take the first candidate at each step, retaining the certificate from the
existing firing enumerator. -/
private def fireTrace (graph : FixtureGraph sigs) (entry : Bank (regs := regs) model) :
    Nat → (before : GraphMarking runtime graph) →
      Option {after : GraphMarking runtime graph // ReflTransGen (Step runtime graph entry) before after}
  | 0, before => some ⟨before, .refl⟩
  | count + 1, before => do
    let next ← (successors runtime graph.toTerm entry PUnit.unit before).head?
    let rest ← fireTrace graph entry count next.val
    pure ⟨rest.val, ReflTransGen.head next.property rest.property⟩

private def replay (graph : FixtureGraph sigs) (entry : Bank (regs := regs) model) (count : Nat) :
    Option {packet : ResultPacket // Finishes runtime graph entry packet} := do
  let trace ← fireTrace graph entry count (RVSDG.NestedTheta.Petri.initial runtime graph)
  match observed : result runtime graph entry trace.val with
  | none => none
  | some packet => some ⟨packet, ⟨trace.val, trace.property, observed⟩⟩

private theorem finishes_of_replay {graph : FixtureGraph sigs}
    {entry : Bank (regs := regs) model} {count : Nat} {packet : ResultPacket}
    (observed : (replay graph entry count).map Subtype.val = some packet) :
    Finishes runtime graph entry packet := by
  cases replayed : replay graph entry count with
  | none => simp [replayed] at observed
  | some completed =>
    rw [replayed] at observed
    exact Option.some.inj observed ▸ completed.property

-- The original net takes its two distinct inner γ feedback arms.
private theorem originalTrueCompletion :
    Finishes runtime (Numbered.lower program) (input true) (.cons (19 : Word i16) .nil) :=
  finishes_of_replay (count := 12) rfl

private theorem originalFalseCompletion :
    Finishes runtime (Numbered.lower program) (input false) (.cons (33 : Word i16) .nil) :=
  finishes_of_replay (count := 12) rfl

-- The linked net takes the specialized child on true and the original child on false.
private theorem linkedTrueCompletion :
    Finishes runtime linked.2 (input true) (.cons (19 : Word i16) .nil) :=
  finishes_of_replay (count := 15) rfl

private theorem linkedFalseCompletion :
    Finishes runtime linked.2 (input false) (.cons (33 : Word i16) .nil) :=
  finishes_of_replay (count := 18) rfl

example : ∃ fuel, runPhi true fuel = some (.cons (19 : Word i16) .nil) :=
  (rows.returns_iff_linked_petri compiled _ _).mpr linkedTrueCompletion

example : ∃ fuel, runPhi false fuel = some (.cons (33 : Word i16) .nil) :=
  (rows.returns_iff_linked_petri compiled _ _).mpr linkedFalseCompletion

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi
