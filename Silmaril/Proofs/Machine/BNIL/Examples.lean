module

-- Kernel reduction of the decimal suffixes in the generated labels.
import all Init.Data.Repr
public import Silmaril.Machine.BNIL.VeIR.Thms
public import Silmaril.Proofs.Machine.BNIL.Admission
public import Silmaril.Proofs.Machine.BNIL.Source

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation.Examples

open Silmaril.Machine.BNIL VeIR.Plan

/-- The back edge feeds the next iteration's phi. The store ignores an
    undefined local in the unselected arm and writes two big-endian bytes.
    A call followed by a tail call reads them with the opposite endianness. -/
def counter : Function := ⟨[0], 5, #[
  ⟨0, [], [], .br 1⟩,
  ⟨1, [⟨1, [(0, 0), (1, 2)]⟩],
    [.assign 2 (.binary .sub (.var 64 1) (.literal 64 1))],
    .condBr (.binary .ne (.var 64 2) (.literal 64 0)) 1 2⟩,
  ⟨2, [], [
    .store 2 .big (.literal 64 0x1000)
      (.select (.literal 1 1) (.literal 16 0x1234) (.var 16 4)),
    .call 3 1 [.literal 64 0x1000]], .ret (.var 16 3)⟩]⟩

def forward : Function :=
  ⟨[0], 1, #[⟨3, [], [], .tailCall 2 [.var 64 0]⟩]⟩

def reader : Function :=
  ⟨[0], 2, #[⟨4, [], [.load 1 2 .little (.var 64 0)], .ret (.var 16 1)⟩]⟩

def trial : Config :=
  ⟨⟨#[counter, forward, reader]⟩, ⟨[⟨0x1000, 3⟩, ⟨0x2000, 1⟩]⟩,
    [⟨0xffffffffffffffff, 0, [3]⟩, ⟨7, 2, [0x1000]⟩], 3⟩

theorem trial_shape : (sites trial).length = 4 ∧ trial.size = 47 ∧
    (emitGraph trial.size "boot" (graph trial)).size = 38 := ⟨rfl, rfl, rfl⟩

/-- This checks the actual lowerer, including both namespace checks. -/
theorem trial_admitted : ∃ m, VeIR.lower trial.p trial.layout trial.calls trial.capacity = .ok m := by
  apply translate_of_labels (c := trial) rfl (by decide) (by decide) rfl rfl
  decide

def mem : Memory := storeBytes {} 0x1000 2 .big 0x1234

private theorem read : loadBytes mem 0x1000 2 .little = .ok 0x3412 := by
  have hh : mem = (({} : Memory).insert 0x1000 0x12).insert 0x1001 0x34 := rfl
  rw [hh]
  simp [loadBytes, List.range'_succ, List.forIn_cons, Std.HashMap.getElem?_insert]
  rfl

def store : MemEvent := ⟨0xffffffffffffffff, .store, 0x1000, 2, 0x1234⟩
def readEvent (tag : UInt64) : MemEvent := ⟨tag, .load, 0x1000, 2, 0x3412⟩
def afterFirst : State := ⟨mem, #[store, readEvent 0xffffffffffffffff]⟩
def afterSecond : State := ⟨mem, afterFirst.trace.push (readEvent 7)⟩
private def loadFrame : Frame := ⟨reader, 4, none, 0, #[some 0x1000, none]⟩
private def saved : Frame := ⟨counter, 2, some 1, 2, #[some 3, some 1, some 0, none, none]⟩
private def st : State := ⟨mem, #[store]⟩

private theorem rdStep (t : UInt64) (trace : Array MemEvent) (stack : Stack) :
    sourceStep trial.p trial.layout t loadFrame stack ⟨mem, trace⟩ =
      .ok (.next {loadFrame with index := 1, vars := #[some 0x1000, some 0x3412]} stack
        ⟨mem, trace.push (readEvent t)⟩) := by
  change stepStmt trial.p trial.layout t loadFrame stack ⟨mem, trace⟩
      (.load 1 2 .little (.var 64 0)) = _
  rw [stepStmt]
  have heval : eval loadFrame.vars (.var 64 0) = .ok 0x1000 := rfl
  have check : checkAccess trial.layout 0x1000 2 = .ok () := rfl
  simp only [heval, check, read, bind, Except.bind]
  rfl

private theorem first : run trial.p trial.layout 0xffffffffffffffff 0 [3] {} 13 =
    .ok (0x3412, afterFirst) := by
  rw [run_eq _ _ _ _ _ _ _ rfl]
  change sourceRun trial.p trial.layout 0xffffffffffffffff 3 loadFrame [(saved, 3)] st = _
  rw [sourceRun, st, rdStep]
  rfl

private theorem second : run trial.p trial.layout 7 2 [0x1000] afterFirst 13 =
    .ok (0x3412, afterSecond) := by
  rw [run_eq _ _ _ _ _ _ _ rfl]
  change sourceRun trial.p trial.layout 7 13 loadFrame [] afterFirst = _
  rw [sourceRun, afterFirst, rdStep]
  rfl

/-- Computing until the two actual memory reads leaves only map lookups.
    Both invocations see the bytes written by the first one. -/
theorem trial_source : runInvocations trial.p trial.layout trial.calls {} 13 =
    .ok ⟨#[0x3412, 0x3412], afterSecond⟩ := by
  change runInvocations trial.p trial.layout
    [⟨0xffffffffffffffff, 0, [3]⟩, ⟨7, 2, [0x1000]⟩] {} 13 = _
  rw [runInvocations_cons _ _ _ _ _ _ rfl]
  simp only [first, bind, Except.bind]
  rw [runInvocations_cons _ _ _ _ _ _ rfl]
  simp only [second, bind, Except.bind]
  rfl

theorem trial_snapshot :
    VeIRCore.expectedSnapshot trial.layout afterSecond.memory =
      [some 0x12, some 0x34, none, none] := by
  have hh : afterSecond.memory = (({} : Memory).insert 0x1000 0x12).insert 0x1001 0x34 := rfl
  rw [hh]
  change [_, _, _, _] = _
  simp only [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]
  rfl

/-- A small fuel budget prevents the first invocation from finishing the
    loop. This error is explicitly outside the semantic-trap conclusion. -/
theorem trial_exhausted :
    runInvocations trial.p trial.layout trial.calls {} 2 =
      .error "instruction budget exhausted" := by
  change runInvocations trial.p trial.layout
    [⟨0xffffffffffffffff, 0, [3]⟩, ⟨7, 2, [0x1000]⟩] {} 2 = _
  rw [runInvocations_cons _ _ _ _ _ _ rfl, run_eq _ _ _ _ _ _ _ rfl]
  rfl

def single (blocks : Array Block) : Config :=
  ⟨⟨#[⟨[], 1, blocks⟩]⟩, ⟨[]⟩, [⟨0, 0, []⟩], 1⟩

def recursive : Config := single #[⟨0, [], [], .tailCall 0 []⟩]

/-- The source accepts a self-tail-call. The expansion rejects the cycle. -/
theorem recursive_rejected :
    recursive.p.validate = .ok () ∧ checkSites recursive = false ∧
    translate recursive = .error "invalid VeIR call, cycle or frame layout" :=
  ⟨rfl, rfl, rfl⟩

def missingIncoming : Config :=
  single #[⟨0, [], [], .br 1⟩, ⟨1, [⟨0, []⟩], [], .ret (.var 64 0)⟩]

theorem missingIncoming_rejected :
    translate missingIncoming = .error "invalid phi operands" := rfl

theorem overlap_rejected :
    translate {trial with layout := ⟨[⟨0x1000, 2⟩, ⟨0x1001, 1⟩]⟩} =
      .error "invalid VeIR memory layout" := rfl

theorem arity_rejected :
    translate {trial with calls := [⟨7, 2, []⟩]} =
      .error "invalid VeIR call, cycle or frame layout" := rfl

theorem capacity_rejected :
    translate {trial with capacity := 2^60} =
      .error "VeIR arena or invocation count exceeds the encoding limits" := rfl

/-- An explicit trap is a valid program with a semantic error on execution. -/
def trapping : Config := single #[⟨0, [], [], .trap⟩]

theorem trapping_admitted :
    (∃ m, VeIR.lower trapping.p trapping.layout trapping.calls trapping.capacity = .ok m) ∧
    runInvocations trapping.p trapping.layout trapping.calls {} 1 = .error "explicit trap" := by
  refine ⟨translate_of_labels (c := trapping) rfl (by decide) (by decide) rfl rfl ?_, ?_⟩
  · decide
  · change runInvocations trapping.p trapping.layout [⟨0, 0, []⟩] {} 1 = _
    rw [runInvocations_cons _ _ _ _ _ _ rfl, run_eq _ _ _ _ _ _ _ rfl]
    rfl

/-- Both admissions and the two observations are kernel theorems. This
    application uses the three actual events, below the coarse bound of 26. -/
theorem trial_simulates :
    ∃ m, VeIR.lower trial.p trial.layout trial.calls trial.capacity = .ok m ∧
      (VeIRCore.exec m (VeIR.fuelBound m trial.calls 13) >>=
        VeIRCore.decodeWire trial.layout trial.calls trial.capacity) =
        .ok (false, #[0x3412, 0x3412], [some 0x12, some 0x34, none, none],
          #[store, readEvent 0xffffffffffffffff, readEvent 7]) := by
  obtain ⟨m, lowered⟩ := trial_admitted
  refine ⟨m, lowered, ?_⟩
  have sim := VeIR.runInvocations_ok lowered trial_source (by change 3 ≤ 3; decide) (Nat.le_refl _)
  rw [← trial_snapshot]
  exact sim

theorem trap_simulates :
    ∃ m, VeIR.lower trapping.p trapping.layout trapping.calls trapping.capacity = .ok m ∧
      ∃ returns bytes events, (VeIRCore.exec m (VeIR.fuelBound m trapping.calls 1) >>=
        VeIRCore.decodeWire trapping.layout trapping.calls trapping.capacity) =
        .ok (true, returns, bytes, events) := by
  obtain ⟨⟨m, lowered⟩, source⟩ := trapping_admitted
  exact ⟨m, lowered, VeIR.runInvocations_trap lowered source (by decide) (by decide) (Nat.le_refl _)⟩

/-- A one-byte region can end exactly at the end of the address space. -/
def last : UInt64 := 0xffffffffffffffff

def boundary : Config :=
  ⟨⟨#[⟨[], 0, #[⟨0, [], [.store 1 .little (.literal 64 last) (.literal 8 42)],
      .ret (.literal 64 7)⟩]⟩]⟩, ⟨[⟨last, 1⟩]⟩, [⟨last, 0, []⟩], 1⟩

def written : State :=
  ⟨storeBytes {} last 1 .little 42, #[⟨last, .store, last, 1, 42⟩]⟩

theorem boundary_source :
    runInvocations boundary.p boundary.layout boundary.calls {} 2 = .ok ⟨#[7], written⟩ := by
  change runInvocations boundary.p boundary.layout [⟨last, 0, []⟩] {} 2 = _
  rw [runInvocations_cons _ _ _ _ _ _ rfl, run_eq _ _ _ _ _ _ _ rfl]
  rfl

/-- The exact one-event bound suffices although the program takes two steps. -/
theorem boundary_simulates :
    ∃ m, VeIR.lower boundary.p boundary.layout boundary.calls 1 = .ok m ∧
      (VeIRCore.exec m (VeIR.fuelBound m boundary.calls 2) >>=
        VeIRCore.decodeWire boundary.layout boundary.calls 1) =
        .ok (false, #[7], [some 42], written.trace) := by
  obtain ⟨m, lowered⟩ := VeIR.lower_of_checks (c := boundary) rfl (by decide) (by decide)
    rfl rfl (by decide)
  have snapshot : VeIRCore.expectedSnapshot boundary.layout written.memory = [some 42] := by
    change [(({} : Memory).insert last 42)[last]?] = _
    simp
  refine ⟨m, lowered, ?_⟩
  rw [← snapshot]
  exact VeIR.runInvocations_ok lowered boundary_source (by change 1 ≤ 1; decide) (Nat.le_refl _)

def deadCycle : Config :=
  single #[⟨0, [], [], .ret (.literal 64 7)⟩, ⟨1, [], [], .tailCall 0 []⟩]

/-- Validation and a concrete source return do not imply call-site admission. -/
theorem deadCycle_rejected :
    deadCycle.p.validate = .ok () ∧
    runInvocations deadCycle.p deadCycle.layout deadCycle.calls {} 1 = .ok ⟨#[7], {}⟩ ∧
    checkSites deadCycle = false ∧
    VeIR.lower deadCycle.p deadCycle.layout deadCycle.calls deadCycle.capacity =
      .error "invalid VeIR call, cycle or frame layout" := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  change runInvocations deadCycle.p deadCycle.layout [⟨0, 0, []⟩] {} 1 = _
  rw [runInvocations_cons _ _ _ _ _ _ rfl, run_eq _ _ _ _ _ _ _ rfl]
  rfl

end Silmaril.Proofs.Machine.BNIL.Simulation.Examples
