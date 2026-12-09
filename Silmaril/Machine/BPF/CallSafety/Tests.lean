module

import Silmaril.Machine.BPF.CallSafety.Thms

namespace Silmaril.Machine.BPF.CallSafety.Tests
open Extended ISA ISA.Extended

/-! A bound Linux helper with hit and miss paths. The supplied key is little-endian 1. -/

def empty : Maps.State := { spec := ⟨.hash, 4, 4, 2, 0⟩, cpus := 1 }
def full : Maps.State := { empty with table := [(Maps.u32 1, [Maps.u32 125])] }

def world (m : Maps.State) : MapBridge.World :=
  { shared := m, memory := Memory.empty.replace 4096 4 fun i => .ro (if i = 0 then 1 else 0) }

theorem keyRegion (m : Maps.State) : Region (world m).memory 4096 4 := by
  refine ⟨by decide, by decide, by decide, .inl (by decide), ?_⟩
  intro i hi
  simp [world, Memory.replace, show 4096 + i < 4100 by omega, Cell.byte?]

example : lookupReady full 0 ∧ lookupReady empty 0 := by decide +kernel
example : lookupReady full 1 = false := by decide +kernel
example : lookupReady { full with table := [(Maps.u32 1, [[1]])] } 0 = false := by decide +kernel

example (cfg : Config) (n : Nat) (e : Fault) (out : State Maps.State) :
    run cfg lookupWord (MapBridge.driver 0) n (initial (world full) 4096) ≠ .stop (.fault e) out :=
  lookup_noFault (by decide +kernel) (lookupWord_accepts rfl rfl) (keyRegion full) e out

def wire (host : Endian) := toBytes host lookupWord

example : checkBytes (lookupPolicy full) .little .linux618 .all 7 (wire .little) := by decide +kernel
example : checkBytes (lookupPolicy full) .big .rfc9669 .all 7 (wire .big) := by decide +kernel
example : checkBytes (lookupPolicy full) .little .linux618 .disabled 7 (wire .little) = false :=
  by decide +kernel
example : checkBytes (lookupPolicy full) .little .linux618 .all 7 (wire .little ++ [0]) = false :=
  by decide +kernel

def exec (m : Maps.State) :=
  runBytes { aligned := true } .linux618 .all (wire .little) (MapBridge.driver 0) 6
    (initial (world m) 4096)

example : (exec full).reason? = some (.exit 125) := rfl
example : (exec empty).reason? = some (.exit 0) := rfl

example : check (lookupPolicy full) 4 lookupWord = false := by decide +kernel
example : check (lookupPolicy full) 7 (lookupWord.set 1 (.core (.wide 1 (.literal 42)))) = false :=
  by decide +kernel
example : check (lookupPolicy full) 7 (lookupWord.set 2 (.kfunc ⟨1, 0⟩)) = false := by decide +kernel
example : check (lookupPolicy full) 7 (lookupWord.set 3 (.core (.ja 0))) = false := by decide +kernel
example : check (lookupPolicy full) 7
    (lookupWord.set 3 (.core (.jump .w32 .eq 0 (.imm 0) 1))) = false := by decide +kernel

/-! A synthetic kfunc in module 2. Explicit failure is compatible with permission. -/

def target : KfuncId := ⟨13, 2⟩
def policy : Policy Imm KfuncId :=
  ⟨.region 8, fun id => if id = .inr target then some ⟨[], .nullable 8⟩ else none⟩

def test := check policy 24

def readBack : Program Imm KfuncId :=
  [.kfunc target, .core (.alu .w64 .mov 6 (.reg 0)), .core (.jump .w64 .ne 6 (.imm 0) 1),
   .core .exit, .core (.loadSigned .h 0 6 6), .core .exit]

example : test readBack := by decide +kernel
example : test (readBack.set 2 (.core (.jump .w64 .eq 6 (.imm 0) 1))) = false := by decide +kernel
example : test (readBack.set 0 (.kfunc ⟨13, 0⟩)) = false := by decide +kernel
example : test (readBack.set 4 (.core (.load .h 0 6 7))) = false := by decide +kernel
example : test (readBack.set 4 (.core (.load .w 0 6 8))) = false := by decide +kernel
example : test (readBack.set 4 (.core (.load .w 0 6 2))) = false := by decide +kernel
example : test (readBack.set 4 (.core (.load .b 0 6 (-1)))) = false := by decide +kernel

/-- A second call ends a borrow even in a saved register. R1 also loses initialization. -/
example : test (readBack.take 4 ++ [.kfunc target, .core (.load .b 0 6 0), .core .exit]) = false :=
  by decide +kernel
example : test [.kfunc target, .core (.alu .w64 .mov 0 (.reg 1)), .core .exit] = false :=
  by decide +kernel

def rejects : Environment Imm KfuncId Unit := fun _ reply => reply = .fail (.rejected .external)

example : Contract policy rejects := fun _ _ _ eq _ _ => by cases eq; rfl
example : (run {} readBack noCalls 1 (initial { shared := (), memory := fun _ => .ro 0 } 4096)).reason?
    = some (.fault (.rejected .external)) := rfl

/-! Composition with the base checker. The frame survives the call. -/

def mixed : Program Imm KfuncId :=
  [.core (.store .w 10 (-4) (.imm 9)), .core (.load .w 6 1 0), .core (.neg .w64 6),
   .core (.load .w 7 1 4), .kfunc target, .core (.load .w 0 10 (-4)),
   .core (.alu .w64 .add 0 (.reg 7)), .core .exit]

example : test mixed := by decide +kernel
example : test (mixed.set 2 (.core (.neg .w64 1))) = false := by decide +kernel
example : test (mixed.set 5 (.core (.load .dw 0 10 (-8)))) = false := by decide +kernel
example : test [.core (.store .w 1 0 (.imm 9)), .core .exit] = false := by decide +kernel
example : test [.core (.load .w 10 1 0), .core .exit] = false := by decide +kernel

/-- Cycle with a returning call. Discovery fuel does not bound execution. -/
example : test [.kfunc target, .core (.ja (-2))] := by decide +kernel

end Silmaril.Machine.BPF.CallSafety.Tests
