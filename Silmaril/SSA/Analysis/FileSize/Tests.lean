module

import Silmaril.SSA.Analysis.FileSize.Thms
meta import Silmaril.SSA.Analysis.FileSize.Thms

/-! Runnable client of the file-size body in Neel Krishnaswami's typed SSA. -/

open Silmaril.SSA.SimpleProfiles Silmaril.SSA.Analysis Silmaril.SSA.Analysis.FileSize

-- The seed alone fails on the backedge. The backedge alone fails at entry.
example : check edges outputs (fun _ => ⟨.known [128]⟩) = false := by decide +kernel
example : check edges outputs (fun _ => ⟨.known [144]⟩) = false := by decide +kernel

-- Retaining either branch alone at the join is unsound.
private def oneBranch (b : Bool) : Assignment (Observed input)
  | .choose => inputs.seed
  | .copy => inputs.next (.select b) inputs.seed

example : check edges inputs (oneBranch false) = false := by decide +kernel
example : check edges inputs (oneBranch true) = false := by decide +kernel

-- Each branch can really reach the leaf, on any initial heap.
example (b : Bool) (h : Heap) : Reachable flow .copy ((base b, 128#64, ()), h) :=
  Reachable.next (F := flow) (.select b) (s := (128#64, h)) (.start rfl) rfl

-- The last edge changes the input to the first one. A single sweep is too short.
private def generated (n : Nat) := propose edges outputs (fun _ => ⟨.known []⟩) n

example : check edges outputs (generated 1) = false := by decide +kernel
example : check edges outputs (generated 2) = true := by decide +kernel

-- Execute both validators and the existing interpreter. This smoke test
-- supplies no proof evidence to the certificates or the copy theorem.
private def demo : Option Nat := do
  let x ← validate? edges inputs_sound sources
  let y ← validate? edges outputs_sound (generated 2)
  let result := Memory.alias grants (.store .i64 0) (.load .i64 24)
    (y.val .copy).values (x.val .copy).values
  guard (result = .noAlias)
  let (_, h) ← (fileSizeBody.tree (64#64, 128#64, ())).runMem grants
    (fun i => if i = 88 then 42 else 0)
  return (load h .i64 128).toNat

/-- info: some 42 -/
#guard_msgs in
#eval demo
