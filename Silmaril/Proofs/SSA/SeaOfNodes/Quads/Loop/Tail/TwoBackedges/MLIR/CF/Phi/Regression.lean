module

import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi.Numbered.Thms

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi

open SeaOfNodes.Diamond (ValueSort dataPorts)
open SeaOfNodes.Loop.MLIR.CF (Op model evalOp)
open SeaOfNodes.MLIR (Word)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Tail.Diamond.MLIR.CF (siteFrame)
open RVSDG (Port)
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

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.MLIR.CF.Phi
