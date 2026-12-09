module

import Silmaril.Machine.BPF.Comparison.Thms

/-! # Worklist, elimination and bytecode comparison vectors -/

namespace Silmaril.Machine.BPF.Comparison.Tests
open Verifier ISA ISA.Extended

-- Duplicate back edges must be popped before the exit state is discovered.
private def duplicate : Transfer Nat
  | 0 => some [0, 0, 1]
  | 1 => some []
  | _ => none

example : budget duplicate [0, 1] = 4 := by decide
example : verify 0 duplicate 3 = false := by decide
example : verify 0 duplicate 4 = true := by decide
example : workCheck 0 duplicate [0, 1, 7, 0] = true := by decide
example : pruneCheck 0 duplicate [0, 1, 7, 0] = true := by decide
example : checkCert 0 duplicate [0, 1, 7, 0] = false := by decide
example : pruneCheck 0 duplicate [1] = false := by decide
example : workCheck 0 duplicate [0] = false := by decide
example : pruneCheck 0 duplicate [] = false := by decide

-- A bad successor propagates backwards over three rounds. The safe cycle survives.
private def cascade : Transfer Nat
  | 0 => some [1]
  | 1 => some [2, 3]
  | 3 => some [3]
  | _ => none

example : prune cascade 1 [0, 1, 2, 3] = [0, 1, 3] := by decide
example : prune cascade 2 [0, 1, 2, 3] = [0, 3] := by decide
example : prune cascade 3 [0, 1, 2, 3] = [3] := by decide
example : pruneCheck 0 cascade [0, 1, 2, 3] = false := by decide
example : workCheck 0 cascade [0, 1, 2, 3] = false := by decide
example : pruneCheck 3 cascade [0, 1, 2, 3] = true := by decide
example : verify 3 cascade 1 = true := by decide

-- R0 = 42. While R1 is nonzero, repeat the comparison. Otherwise return R0.
private def branch : List Concrete :=
  [.core (.alu .w64 .mov 0 (.imm 42)), .core (.jump .w64 .ne 1 (.imm 0) (-1)), .core .exit]

private def wire : List Byte :=
  [0xb7, 0, 0, 0, 42, 0, 0, 0,
   0x55, 1, 0xff, 0xff, 0, 0, 0, 0,
   0x95, 0, 0, 0, 0, 0, 0, 0]

private def jump := Safety.entry.write 0
private def cert := [Safety.entry, jump, jump.advance 1]
private def pool : Producer Imm KfuncId :=
  fun _ => [jump.advance 1, jump.advance 99, jump, Safety.entry, jump]

private theorem dec : fromBytes .little .linux618 .all wire = some branch := by decide +kernel
private theorem valid : checkCert Safety.entry (Safety.transfer branch) cert := by decide +kernel

example (n : Nat) (h : 7 ≤ n) : Safety.checkBytes .little .linux618 .all n wire :=
  checkBytes_of_certificate dec valid h

example : pruneBytes .little .linux618 .all pool wire = true := by decide +kernel
example : workBytes .little .linux618 .all pool wire = true := by decide +kernel
example : pruneBytes .little .linux618 .all (fun _ => [Safety.entry, jump]) wire = false :=
  by decide +kernel
example : pruneBytes .little .linux618 .all pool [0xb7] = false := by decide +kernel
example : workBytes .little .linux618 .all pool [0xb7] = false := by decide +kernel
example : pruneProgram (discovered 3) branch = false := by decide +kernel
example : pruneProgram (discovered 4) branch = true := by decide +kernel
example : Safety.FaultFree branch := pruneProgram_sound pool branch (by decide +kernel)

-- This program is structurally well-formed and VM-safe. Fuel cannot repair the precision loss.
example : fromBytes .little .rfc9669 .disabled (toBytes .little deadArm) = some deadArm :=
  by decide +kernel
example (n : Nat) : Safety.FaultFree deadArm ∧ Safety.check n deadArm = false :=
  ⟨deadArm_safe, deadArm_rejected n⟩

end Silmaril.Machine.BPF.Comparison.Tests
