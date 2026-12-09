module

import Silmaril.Machine.BPF.MapBridge.Thms
import Silmaril.Machine.BPF.MapBridge.Fixtures

namespace Silmaril.Machine.BPF.MapBridge.Tests
open Fixtures

example : fromSections btf data (fun _ => none) = none := by decide +kernel
example : fromSections btf data (fun _ => some 0) = none := by decide +kernel
example : fromSections btf (data.take 63) symbols = none := by decide +kernel
example : fromSections btf (data.set 20 1) symbols = none := by decide +kernel

/-- The template FD selects metadata. Installing an actual reference is
a separate update. Userspace lookup returns the inner ID. -/
def outerId : Option Maps.Bytes := do
  let ms ← fromSections btf data symbols
  let inner ← ms[0]?
  let outer ← ms[1]?
  let dir : Maps.Directory := fun fd =>
    if fd == 7 then some ⟨42, inner.decl.outer.spec⟩ else none
  let m ← ((outer.decl.outer.create 9 7).initialOuter dir).toOption
  let m ← (m.update dir (Maps.u32 1) 7 Maps.anyFlag).toOption
  (m.lookupId (Maps.u32 1)).toOption

example : outerId = some [42,0,0,0] := by
  rw [outerId, clang_maps]
  rfl

def modern : Option Maps.State := do
  let b ← (← fromSections btf data symbols).head?
  (b.decl.outer.create 9 0).initial 2 |>.toOption

def legacy : Option Maps.State := do
  let d ← Maps.Legacy.decode old
  ({ fields := d } : Maps.Create).initial 2 |>.toOption

def emptyMap : Maps.State := { spec := counter.spec, cpus := 2 }

theorem same_map : modern = some emptyMap ∧ legacy = some emptyMap := by
  rw [modern, clang_maps, legacy, clang_legacy]
  exact ⟨rfl, rfl⟩

/-- Prepare initialized words on the Extended stack. R6 and R7 survive
helper calls. The wide FD relocation occupies two instruction slots. -/
def setup : List ISA.Extended.Concrete :=
  [.core (.wide 6 (.mapFd 7)),
   .core (.store .w 10 (-8) (.imm 1)), .core (.store .w 10 (-4) (.imm 125)),
   .core (.alu .w64 .mov 7 (.reg 10)), .core (.alu .w64 .add 7 (.imm (-8)))]

def args : List ISA.Extended.Concrete :=
  [.core (.alu .w64 .mov 1 (.reg 6)), .core (.alu .w64 .mov 2 (.reg 7))]

def insert : List ISA.Extended.Concrete :=
  args ++ [.core (.alu .w64 .mov 3 (.reg 7)), .core (.alu .w64 .add 3 (.imm 4)),
           .core (.alu .w64 .mov 4 (.imm 1)), .helper 2]

def lookup := args ++ [.helper 1]
def delete := args ++ [.helper 3]

def program := setup ++ insert ++ lookup ++ [.core (.load .w 8 0 0)] ++
  delete ++ lookup ++ [.core .exit]

def exec (p : List ISA.Extended.Concrete) (m : Maps.State) :=
  run 7 1 p.length (ISA.Extended.toBytes .little p) { shared := m }

def observe (m : Maps.State) : Option Extended.Stop × Option Extended.Word × Option Maps.Slots :=
  let r := exec program m
  (r.reason?, r.state.regs 8, r.state.world.shared.view (Maps.u32 1))

/-- R8 saved the looked-up value. After deletion, R0 is NULL and the
shared table has no such key. Both C objects yield this execution. -/
example : modern.map observe = some (some (.exit 0), some 125, none) ∧
    legacy.map observe = modern.map observe := by
  rw [same_map.1, same_map.2]
  exact ⟨rfl, rfl⟩

example : (run 8 0 1 (ISA.Extended.toBytes .little setup) { shared := emptyMap }).reason? =
    some (.fault (.rejected .relocation)) := rfl

example : (exec (setup ++ insert ++ insert ++ [.core .exit]) emptyMap).reason? =
    some (.exit (-17)) := rfl

example : (exec (setup ++ insert ++ lookup ++ [.core (.store .w 0 0 (.imm 99))])
    emptyMap).reason? = some (.fault (.ub .unwritable)) := rfl

example : (exec (setup ++ insert ++ lookup ++ [.core (.alu .w64 .mov 9 (.reg 0))] ++
    delete ++ [.core (.load .w 0 9 0)]) emptyMap).reason? = some (.fault (.ub .unreadable)) := rfl

example : (exec [ .core (.wide 1 (.mapFd 7)), .helper 1 ] emptyMap).reason? =
    some (.fault (.rejected .external)) := rfl

def pcArray : Maps.State := { spec := ⟨.percpuArray, 4, 4, 2, 0⟩, cpus := 2 }

def onCpu1 : Maps.State :=
  (pcArray.updateLane (Maps.u32 1) 1 (Maps.u32 125) Maps.exist).toOption.getD pcArray

def sum : Callback Nat := fun _ _ v acc => (.more, acc + Maps.unsigned v)
def first : Callback Nat := fun _ k _ _ => (.stop, Maps.unsigned k)

example : forEachMap onCpu1 0 0 sum 0 = some ⟨2, 0⟩ := rfl
example : forEachMap onCpu1 1 0 sum 0 = some ⟨2, 125⟩ := rfl
example : forEachMap onCpu1 1 0 first 7 = some ⟨1, 0⟩ := rfl
example : forEachMap onCpu1 1 1 sum 7 = some ⟨-22, 7⟩ := rfl
example : snapshot onCpu1 2 = none := rfl
example : (exec (setup ++ args ++ [.core (.alu .w64 .mov 3 (.imm 0)), .helper 195,
    .core (.load .w 0 0 0), .core .exit]) onCpu1).reason? = some (.exit 0) := rfl

/-- Callback 33 copies the low byte into an initialized stack context and
stops. The driver supplies this function directly. -/
def callbacks : Callbacks := fun id =>
  if id == 33 then some fun ctx _ _ v mem =>
    (.stop, mem.replace ctx.toNat 1 fun _ => .rw (v.headD 0).toBitVec)
  else none

def visit : List ISA.Extended.Concrete :=
  setup ++ insert ++ [.core (.alu .w64 .mov 1 (.reg 6)), .core (.alu .w64 .mov 2 (.imm 33)),
    .core (.alu .w64 .mov 3 (.reg 7)), .core (.alu .w64 .mov 4 (.imm 0)),
    .helper 164, .core (.load .w 8 7 0), .core .exit]

def visited :=
  Extended.runBytes (config 7) .linux618 .all (ISA.Extended.toBytes .little visit)
    (withCallbacks callbacks 1) visit.length (start { shared := emptyMap })

example : visited.reason? = some (.exit 1) ∧ visited.state.regs 8 = some 125 ∧
    visited.state.world.shared.view (Maps.u32 1) = some [Maps.u32 125] := ⟨rfl, rfl, rfl⟩

end Silmaril.Machine.BPF.MapBridge.Tests
