module

public import Silmaril.Machine.BPF.Isolation.Thms

/-! The two invocations store different R1 values at exactly the same R10 displacement. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Isolation.Vectors

open Extended

def echoStack : Program Unit Empty :=
  [.core (.store .b 10 (-1) (.reg 1)), .core (.load .b 0 10 (-1)), .core .exit]

def pair (_ : Bool) := echoStack
def ctx (j : Bool) : Word := if j then 13 else 29
def addr : Nat := frameBase 0 + 511
def world : World Nat := { memory := fun _ => .ro 99, shared := 0 }
def cfg : Config := { aligned := true }
def disabled : Environment Unit Empty Nat := fun _ _ => False
def allReplies : Environment Unit Empty Nat := fun _ _ => True

theorem checker : Safety.check 4 echoStack = true := by decide +kernel

theorem pair_checked : accepted 4 pair := fun _ => checker

theorem sequential_safe : Semantics.safePrograms (sequential cfg disabled) echoStack :=
  sequential_sound 4 echoStack checker

theorem concurrent_safe : Semantics.safePrograms (profile Safety.FaultFree cfg disabled) pair :=
  concurrent_sound 4 pair pair_checked

def order (j : Bool) := [j, !j, true, false, true, false]
def exec (j : Bool) := schedule cfg pair (noCalls 0) (order j) (start world ctx)
def output (j : Bool) := (exec j).getD ([], start world ctx)

theorem runs (j : Bool) : exec j = some (output j) := by cases j <;> rfl

theorem separate_bytes (j : Bool) :
    ((output j).2.1 true).state.world.memory addr = .rw 13 ∧
    ((output j).2.1 false).state.world.memory addr = .rw 29 ∧
    (output j).2.2.memory addr = .ro 99 := by
  cases j <;> exact ⟨rfl, rfl, rfl⟩

theorem both_return (j : Bool) :
    (profile Safety.FaultFree cfg disabled).allows pair (world, ctx)
      (.finite (output j).1 (.returned (ctx, (output j).2.2))) := by
  apply (checked_env_iff (env := allReplies) pair_checked).mp
  refine schedule_allows (d := noCalls 0) (env := allReplies) (ps := pair) (fun _ => trivial)
    (fun _ => Safety.check_sound 4 _ checker) (runs j) ?_
  refine ⟨rfl, ?_⟩
  intro k
  cases j <;> cases k <;> rfl

theorem stopped_disabled : turn cfg pair (noCalls 0) true (output true).2 = none := rfl

/-! A synthetic helper replaces its entire view between the checked peer's store and load. -/

def mixed (j : Bool) : Program Unit Empty := if j then echoStack else [.helper ()]

def replaceWorld : Oracle Unit Empty Nat :=
  fun _ => .terminate 5 { memory := fun _ => .rw 44, packet := [8], shared := 1 }

def external := schedule cfg mixed replaceWorld [true, false, true, true] (start world ctx)
def result := external.getD ([], start world ctx)

theorem external_runs : external = some result := rfl

theorem external_effects :
    (result.2.1 true).state.world.memory addr = .rw 13 ∧
    (result.2.1 false).state.world.memory addr = .rw 44 ∧
    result.2.2.memory addr = .ro 99 ∧ result.2.2.memory 0 = .rw 44 ∧
    result.2.2.shared = 1 ∧ result.2.2.packet = [8] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mixed_returns :
    (profile (fun _ => True) cfg (fun q a => a = replaceWorld q)).allows mixed (world, ctx)
      (.finite result.1 (.returned (fun j => if j then 13 else 5, result.2.2))) := by
  refine schedule_allows (support := fun _ => True) (ps := mixed) (d := replaceWorld)
    (env := fun q a => a = replaceWorld q) (fun _ => rfl) (fun _ => trivial) external_runs ?_
  exact ⟨rfl, fun j => by cases j <;> rfl⟩

/-- Unranked acceptance permits infinite executions. -/
def loop : Program Unit Empty := [.core (.ja (-1))]

theorem checked_loop : Safety.check 2 loop = true := by decide +kernel

theorem isolated_loop :
    ∃ es, (profile Safety.FaultFree cfg disabled).allows (fun _ : Unit => loop)
      (world, fun _ => 0) (.diverges es) := by
  have hs := Safety.check_sound 2 loop checked_loop
  have path : ∃ es, (Semantics.extendedProfile Safety.FaultFree cfg disabled
      (fun v => initial world v)).allows loop 0 (.diverges es) :=
    Semantics.extended_diverges.mpr ⟨hs, fun _ => initial world 0, rfl, fun _ => rfl⟩
  obtain ⟨es, hr⟩ := path
  exact ⟨_, (singleton_iff world 0 (.diverges es)).mpr ⟨_, hr, rfl⟩⟩

end Silmaril.Machine.BPF.Isolation.Vectors
