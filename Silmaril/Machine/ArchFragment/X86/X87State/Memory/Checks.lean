module

import Silmaril.Machine.ArchFragment.X86.X87State.Memory.Thms
meta import Silmaril.Machine.ArchFragment.X86.X87State.Memory.Concrete

/-! # Operand traffic, status, prefix effects and the FRSTOR layout -/

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.Process (Memory)
open Silmaril.X86 (Byte Word)
open Silmaril.X86.Features.Fpu (decode)
open MemInterface V2.X86

private def blank := project .reset
private def pending := { blank with status := 0x8081 }
private def raw := blank.push ⟨0x7FFF, 7⟩
private def image : List Byte := [7, 0, 0, 0, 0, 0, 0, 0, 0xFF, 0x7F]

private def mapped (size : Nat) (bs : List Byte := []) : Memory :=
  ⟨[⟨16, size, ⟨true, true, false⟩⟩], Memory.install ∅ 16 bs⟩

private inductive Event where
  | read (address : Word) (size : Nat) (ok : Bool)
  | write (address : Word) (size : Nat) (ok : Bool)
  | barrier
  deriving DecidableEq, Repr

private def event : Logged.Exchange x86Interface → Event
  | ⟨.read n _ req, r⟩ => .read req.address n (Except.isOk r)
  | ⟨.write n _ req _ _, r⟩ => .write req.address n (Except.isOk r)
  | ⟨.barrier _, _⟩ => .barrier

private def run (i : MemOp) (s : State) (mem : Memory) (g : Access := .whole) :
    Outcome × Memory × List Event :=
  let (o, next, es) := Supported.run (Logged.instrument process) ((Op.memory i 16).free s g) (mem, [])
  (o, next, es.map event)

private def failure : Outcome → Option Stop
  | .ok _ => none
  | .error e => some e

-- Pure and held instructions make no requests, even with a cut.
example : (Op.localOp .fchs).free raw (.cut 8) = .ret (PureOp.fchs.eval raw) := rfl

private def held := run (.fstp .f80) { blank with control := 0x037E } (mapped 0)
#guard held.2.2 == [] && held.1.toOption.map (·.pending) == some true

-- ES precedes a waiting load. FNSTSW stores the pending status without waiting.
private def trapped := run (.fld .f80) pending (mapped 0)
#guard trapped.2.2 == [] && failure trapped.1 == some (.fault (.x87Exception 0x8081))
#guard (run .fnstsw pending (mapped 2)).2.1.readBytes 16 2 == some [0x81, 0x80]

-- FLDCW unmasks an existing exception. Narrow FLD pushes an unmasked
-- denormal while setting ES, matching the special rule for memory sources.
private def cw := run .fldcw { blank with status := 1 } (mapped 2 [0x7E, 3])
#guard cw.1.toOption.map (fun s => (s.control, s.pending)) == some (0x037E, true)
private def denorm := run (.fld .f32) { blank with control := 0x037D } (mapped 4 [1, 0, 0, 0])
#guard denorm.1.toOption.map (fun s => (s.top, s.pending)) == some (7, true)

-- Raw m80, explicit J bit clear. Only a successful store pops.
private def saved := run (.fstp .f80) raw (mapped 10)
#guard saved.2.2 == [.write 16 10 true] && saved.2.1.readBytes 16 10 == some image
#guard saved.1.toOption.map (·.top) == some 0

private def loaded := run (.fld .f80) blank saved.2.1 (.cut 8)
#guard loaded.2.2 == [.read 16 8 true, .read 24 2 true]
#guard loaded.1.toOption.map (·.st 0) == some ⟨0x7FFF, 7⟩

-- Same initial permissions, different request boundaries.
private def short := mapped 8
private def whole := run (.fstp .f80) raw short
private def split := run (.fstp .f80) raw short (.cut 8)
#guard whole.2.2 == [.write 16 10 false] && whole.2.1.readBytes 16 8 == none
#guard split.2.2 == [.write 16 8 true, .write 24 2 false]
#guard split.2.1.readBytes 16 8 == some (image.take 8)
#guard failure split.1 == some (.fault .dataFault) && failure whole.1 == failure split.1
#guard (run (.fld .f80) blank short (.cut 8)).2.2 == [.read 16 8 false]

-- Regions must not run the suffix after the second write fails.
private def pair := Logged.Regions.resume ((Op.memory (.fstp .f80) 16).region raw (.cut 8))
  fun s => (Op.memory .fnstcw 16).region s
private def stopped := Supported.run (Logged.instrument process) pair (short, [])
#guard stopped.2.2.map event == split.2.2
#guard match stopped.1 with
  | .error (.fault (s, .fault .dataFault)) => s.top == 7 && s.st 0 == raw.st 0
  | _ => false

#guard (Access.cut 1).splitAt 0xFFFFFFFFFFFFFFFF 2 == none

-- SW selects TOP = 7. Only R7 is occupied. Recompute the stale tag from the image.
private def env : List Byte :=
  [0xFF, 0xFF, 0, 0, 0, 0x38, 0, 0, 0xFF, 0x3F] ++ List.replicate 18 0
private def restored := run .frstor blank (mapped 108 (env ++ image ++ List.replicate 70 0))
#guard restored.2.2 == [.read 16 108 true]
#guard restored.1.toOption.map (fun s => (s.control, s.tag, s.top, s.read 7, s.st 0)) ==
  some (0x1F7F, 0xBFFF, 7, ⟨0x7FFF, 7⟩, ⟨0x7FFF, 7⟩)
#guard (run .fldenv blank (mapped 28 env)).1.toOption.map (·.tag) == some 0x7FFF
#guard failure (run .fnsave pending short).1 == some .unmodeled

-- RIP-relative address uses the following RIP. FWAIT is a separate instruction.
private def relative : Silmaril.X86.Ext.Mem := ⟨.rip, none, 2, fun _ => rfl⟩
private def cpu := Silmaril.X86.Features.State.ofCore
  { regs := fun _ => 0, rip := 8, flags := ⟨none, none, none, none, none, none⟩ }

#guard decode [0xDB, 0x2D, 2, 0, 0, 0] == some (.fld .f80 relative, 6)
#guard decode [0x66, 0xDB, 0x2D, 2, 0, 0, 0] == none
#guard decode [0x9B, 0xDB, 0xE3] == some (.nullary .fwait, 1)
#guard ((Decoded.memory (.fld .f80) relative).run cpu 6 saved.2.1).2.map event == [.read 16 10 true]

/-- info: 'Silmaril.Machine.ArchFragment.X87State.step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_eq

/-- info: 'Silmaril.Machine.ArchFragment.X87State.decoded_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decoded_exec

/-- info: 'Silmaril.Machine.ArchFragment.X87State.whole_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whole_frame

/-- info: 'Silmaril.Machine.ArchFragment.X87State.evalM_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalM_bind

end Silmaril.Machine.ArchFragment.X87State
