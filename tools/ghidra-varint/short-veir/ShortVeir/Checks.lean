module

import all ShortVeir.Thms
import all ShortVeir.Binding
import all ShortVeir.Mutations
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace ShortVeir
open Veir Silmaril.Machine.Ghidra.Varint
variable {ctx : WfIRContext OpCode} {fn : OperationPtr} (cert : Accepted ctx fn)
variable {m : MemoryState}

/-- A reversed pair of stores cannot be an execution even when its
final bytes and return count would agree. -/
private theorem reversed (obj : m.objects = objects) :
    ¬ Returns cert (inputs 192 128) m 19 [event 1 0 16 1 129, event 1 0 17 1 0]
      (save (save m 17 1 0) 16 1 129) 2 := by
  rintro ⟨_,bad,_,_⟩
  obtain ⟨_,good,_,_⟩ := put_two cert 128 (by decide) (by decide) obj
  have h := congrArg (fun tape => tape.head?.bind (fun row => row[2]?.bind unsigned))
    (bad.unique good).2.1
  change some 16 = some 17 at h
  contradiction

/-- Reject canonicalizing the return count on the valid overlong zero. -/
private theorem wrong_count (obj : m.objects = objects)
    (a : present m 16 128) (b : present m 17 0) :
    ¬ Returns cert (inputs 272 0) m 26
      [event 0 0 16 1 128, event 0 0 17 1 0, event 1 1 32 8 0] (save m 32 8 0) 1 := by
  rintro ⟨_,bad,_,one⟩
  obtain ⟨_,good,_,two⟩ := get_two cert 128 0 (by decide) (by decide) obj a b
  cases (bad.unique good).2.2.2
  have h := congrArg (Option.bind · unsigned) (one.2.2.1.symm.trans two.2.2.1)
  change some 1 = some 2 at h
  contradiction

end ShortVeir

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut roots : Nat := 0
  let mut edits : Nat := 0
  for (name, info) in env.constants do
    let mod := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `ShortVeir.Checks
    unless (`ShortVeir).isPrefixOf mod && mod != `ShortVeir.Reify do continue
    for ax in (← collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    checked := checked + 1
    if mod == `ShortVeir.Thms && name.getPrefix == `ShortVeir && info.isTheorem then roots := roots + 1
    if mod == `ShortVeir.Mutations && info.isTheorem &&
        (name.toString.splitOn ".").getLast!.startsWith "reject_" then edits := edits + 1
  unless roots ≥ 18 && edits ≥ 6 do throwError "Missing theorem roots or mutation proofs ({roots}, {edits})"
  logInfo m!"Transitive axiom audit passed for {checked} declarations, including {roots} API theorems and {edits} edit proofs"
