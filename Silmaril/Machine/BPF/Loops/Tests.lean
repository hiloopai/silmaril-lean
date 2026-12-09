module

public import Silmaril.Machine.BPF.Loops.Thms

/-! # Kernel-checked vectors for Linux BPF loop observations -/

@[expose] public section

namespace Silmaril.Machine.BPF.Loops.Tests

def collect {α : Type} (x : α) (xs : List α) : Control × List α :=
  (.more, xs ++ [x])

def untilTwo (i : UInt64) (s : Nat) : Control × Nat :=
  (if i = 2 then .stop else .more, 10 * s + i.toNat)

theorem truncated_bound :
    bounded collect (min 65535 4) [] = ⟨4, .more, [0, 1, 2, 3]⟩ := by decide

def halve (n : Nat) : Option (Control × Nat) :=
  if n = 0 then none else some (.more, n / 2)

theorem state_guard :
    guarded halve 5 0 13 = some ⟨4, .more, 0⟩ ∧ guarded halve 4 0 13 = none := by decide

theorem loop_empty : bpfLoop 0 0 untilTwo 1 = ⟨0, 1⟩ := by decide

theorem loop_break : bpfLoop 8 0 untilTwo 1 = ⟨3, 1012⟩ := by decide

theorem loop_limit : bpfLoop 8388608 0 untilTwo 1 = ⟨3, 1012⟩ := by decide

theorem loop_too_big : bpfLoop 8388609 0 untilTwo 1 = ⟨-7, 1⟩ := by decide

theorem flags_first : bpfLoop 8388609 1 untilTwo 1 = ⟨-22, 1⟩ := by decide

def mapVisit (map key value : Nat) (s : List Nat) : Control × List Nat :=
  (if key = 3 then .stop else .more, s ++ [map + key * value])

theorem map_break :
    bpfForEachMapElem 7 [(2, 4), (3, 5), (1, 8)] 0 mapVisit [] = ⟨2, [15, 22]⟩ := by decide

theorem map_flags :
    bpfForEachMapElem 7 [(3, 4)] 2 mapVisit [1] = ⟨-22, [1]⟩ := by decide

theorem map_exhaust :
    bpfForEachMapElem 7 [(2, 4), (1, 3)] 0 mapVisit [] = ⟨2, [15, 10]⟩ := by decide

theorem numeric_example : bpfFor 2 5 collect [] = ⟨3, .more, [2, 3, 4]⟩ := by decide

theorem numeric_min :
    drive numPull collect 3 0 (.active (numInit (-2147483648) (-2147483646))) [] =
      some (⟨2, .more, [-2147483648, -2147483647]⟩, .free) := by decide

theorem numeric_max :
    drive numPull collect 2 0 (.active (numInit 2147483646 2147483647)) [] =
      some (⟨1, .more, [2147483646]⟩, .free) := by decide

theorem numeric_limits :
    (numNew (-2147483648) 2147483647).rc = -7 ∧
    (numNew (-4) 8388604).cursor.size = maxLoops ∧
    (numNew 9 9).rc = 0 ∧ (numNew 9 9).cursor.size = 0 := by decide

theorem failed_new_cleanup :
    (numNew 3 2).rc = -22 ∧
    drive numPull collect 1 0 (.active (numInit 3 2)) [] = some (⟨0, .more, []⟩, .free) :=
  by decide

theorem break_cleanup :
    drive numPull (fun x _ => (.stop, x)) 1 0 (.active (numInit (-2) 1)) 0 =
      some (⟨1, .stop, -2⟩, .free) := by decide

theorem invalid_lifecycle :
    (Slot.free.next numPull) = none ∧
    (Slot.drained.new (numInit 0 1)) = none ∧
    (Slot.drained.next numPull) = some (none, .drained) := by decide

theorem repeat_count :
    bpfRepeat 5 (fun n => (.more, n + 2)) 1 = ⟨5, .more, 11⟩ := by decide

theorem bit_boundary :
    (bitsNew #[0x8000000000000001, 5]).cursor.view = [0, 63, 64, 66] := by decide +kernel

theorem empty_bits : (bitsNew #[]).rc = -22 := by decide

theorem oversized_bits : (bitsNew (Array.replicate 512 0)).rc = -7 := by
  simp [bitsNew, Created.empty]

def tasks (flags : UInt32) : Created Nat :=
  taskNew ⟨0, []⟩ [⟨7, [8, 9]⟩, ⟨12, []⟩] (some ⟨8, [9]⟩) flags

theorem task_modes :
    (tasks 0).cursor.view = [0, 7, 12] ∧ (tasks 1).cursor.view = [0, 7, 8, 9, 12] ∧
    (tasks 2).cursor.view = [8, 9] ∧ (tasks 3).rc = -22 ∧
    (taskNew ⟨0, []⟩ [] none 2).rc = -22 := by decide

/-- Retry the first object once. Emit a trailer even though stop returns 1. -/
def emit : Program UInt8 Nat := fun _ seq x n =>
  match x with
  | none => (.retry, [255, seq.toUInt8], n + 1)
  | some byte => (if n = 0 then .retry else .accept, [byte, seq.toUInt8], n + 1)

theorem retry_then_finish :
    let q := Session.start 42 [7, 8]
    let a := tick emit q 0
    let b := tick emit a.session a.state
    let c := tick emit b.session b.state
    let d := tick emit c.session c.state
    a = ⟨q, -11, [], 1⟩ ∧ b.output = [7, 0] ∧ c.output = [8, 1] ∧
      d = ⟨⟨42, 1, [], true⟩, 0, [255, 1], 4⟩ ∧
      tick emit d.session d.state = ⟨d.session, 0, [], 4⟩ := by decide

end Silmaril.Machine.BPF.Loops.Tests
