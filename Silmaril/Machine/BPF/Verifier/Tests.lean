module

import Silmaril.Machine.BPF.Verifier.Thms

/-! # Kernel-checked vectors for the decoded verifier profile -/

namespace Silmaril.Machine.BPF.Verifier.Tests
open Fragment

private def nonzero : Checker Nat := fun n => n != 0
private def small : Checker Nat := fun n => decide (n < 3)

example : consensus [] 0 = true ∧ alternatives [] 0 = false := by decide
example : consensus [nonzero, small] 2 = true := by decide
example : consensus [nonzero, small] 3 = false ∧ alternatives [nonzero, small] 3 = true :=
  by decide
example : translated (fun _ : Nat => none) small 0 = false := by decide

-- Distinct implementation labels may have the same acceptance set.
example : Below (fun _ : Bool => small) true false ∧ Below (fun _ : Bool => small) false true :=
  ⟨fun _ h => h, fun _ h => h⟩

/-- A test observer. Only a halt within the budget returns a word. -/
private def result (p : Program) : Nat → State → Option Word
  | 0, _ => none
  | n + 1, s =>
    match exec p s with
    | .halt w => some w
    | .fault => none
    | .next t => result p n t

private def stackCopy : Program :=
  [.load 2 1 0, .mov 3 10, .addImm 3 (-512), .store 3 0 2, .load 0 10 (-512), .exit]

private theorem stackCopyAccepted : check 6 stackCopy = true := by decide +kernel
example : check 5 stackCopy = false := by decide +kernel
example : Safe (system stackCopy) := check_sound 6 stackCopy stackCopyAccepted
example : result stackCopy 6 (initial 123) = some 123 := by decide +kernel

private def branch : Program :=
  [.load 0 1 0, .jeqImm 0 0 1, .addImm 0 (-1), .exit]

example : check 5 branch = true := by decide +kernel
example : result branch 4 (initial 0) = some 0 := by decide +kernel
example : result branch 4 (initial 11) = some 10 := by decide +kernel

private def afterLoad := entry.write 0 .scalar

-- The taken edge reaches exit. Omitting fallthrough must still fail.
example : checkCert entry (transfer branch) [entry, afterLoad, { afterLoad with pc := 3 }] =
    false := by decide +kernel
example : checkCert entry (transfer branch) [{ afterLoad with pc := 3 }] = false := by decide +kernel

-- A join with a store on only one path cannot justify a load on both paths.
example : check 10 [.load 0 1 0, .jeqImm 0 0 1, .store 10 (-8) 0, .load 0 10 (-8), .exit] =
    false := by decide +kernel

-- Both branches are checked even after a constant assignment.
example : check 5 [.movImm 0 0, .jeqImm 0 0 1, .mov 0 2, .exit] = false := by decide +kernel

-- Fetch, fallthrough, entry and register checks.
example : check 1 [] = false := by decide +kernel
example : check 2 [.movImm 0 0] = false := by decide +kernel
example : check 2 [.ja (-2)] = false := by decide +kernel
example : check 2 [.ja 1, .exit] = false := by decide +kernel
example : check 1 [.exit] = false := by decide +kernel
example : check 2 [.mov 0 2, .exit] = false := by decide +kernel
example : check 2 [.mov 0 10, .exit] = false := by decide +kernel
example : check 2 [.addImm 0 1, .exit] = false := by decide +kernel

-- Topmost slot, signed immediate, modular wrap, and overwrite.
private def overwrite : Program :=
  [.movImm 0 (-1), .store 10 (-8) 0, .addImm 0 1, .store 10 (-8) 0, .load 0 10 (-8), .exit]

example : check 6 overwrite = true := by decide +kernel
example : result overwrite 6 (initial 0) = some 0 := by decide +kernel

-- Alignment, both range limits, initialization, pointer provenance and context permissions.
example : check 3 [.movImm 0 1, .store 10 (-9) 0, .exit] = false := by decide +kernel
example : check 3 [.movImm 0 1, .store 10 (-520) 0, .exit] = false := by decide +kernel
example : check 3 [.movImm 0 1, .store 10 0 0, .exit] = false := by decide +kernel
example : check 2 [.load 0 10 (-8), .exit] = false := by decide +kernel
example : check 3 [.movImm 0 0, .load 0 0 (-8), .exit] = false := by decide +kernel
example : check 3 [.movImm 0 0, .store 10 (-8) 10, .exit] = false := by decide +kernel
example : check 3 [.movImm 0 0, .store 1 0 0, .exit] = false := by decide +kernel
example : check 2 [.load 0 1 8, .exit] = false := by decide +kernel
example : check 4 [.mov 2 10, .addImm 2 1, .movImm 0 0, .exit] = false := by decide +kernel

-- The accepted certificate covers a concrete self-loop for every input.
private def loop : Program := [.ja (-1)]

example : check 0 loop = false := by decide +kernel
example : check 1 loop = true := by decide +kernel
example (input : Word) : (system loop).step (initial input) (initial input) := by rfl

private theorem noSelfStep {s : State} (h : Acc (fun t s => (system loop).step s t) s) :
    ¬ (system loop).step s s := by
  induction h with
  | intro s _ ih => exact fun step => ih s step step

example : ¬ Terminates (system loop) :=
  fun h => noSelfStep (h (initial 0) ⟨0, rfl⟩) rfl

private def rank (a : Shape) := branch.length - a.pc.toNat

example : checkRanked 1 rank loop = false := by decide +kernel
example : checkRanked 5 (fun _ => 0) branch = false := by decide +kernel
example : Safe (system branch) ∧ Terminates (system branch) :=
  checkRanked_sound 5 rank branch (by decide +kernel)

end Silmaril.Machine.BPF.Verifier.Tests
