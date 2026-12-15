module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Thms

/-! Executable admission checks and witnesses for the low-level lock's slow path. -/

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexABI

open Futex (Addr Slots)
open Silmaril.X86.MemoryModel.Tso (Mem)

private def a : Addr := ⟨4096, by decide, by decide⟩
private def key (b : Addr) := some b
private def mem : Mem := fun i => if i = 4096 then some 2 else some 0

-- The four opcodes, unused registers and the signed wake-count boundary.
example : decode .processPrivate 202 [4096, 128, 2, 0, 77, 99] = some ⟨.wait, a, 2⟩ := rfl
example : decode .processPrivate 202 [4096, 129, 1] = some ⟨.wake, a, 1⟩ := rfl
example : decode .shared 202 [4096, 0, 2, 0] = some ⟨.wait, a, 2⟩ := rfl
example : decode .shared 202 [4096, 1, 0x7fffffff, 42] = some ⟨.wake, a, 0x7fffffff⟩ := rfl
example : decode .shared 202 [4096, 1, 0x80000000] = none := rfl
example : decode .shared 202 [4096, 1, 0] = none := rfl

-- Wrong architecture, mode, op, timeout, missing argument, misalignment.
example : decode .shared 98 [4096, 0, 2, 0] = none := rfl
example : decode .processPrivate 202 [4096, 0, 2, 0] = none := rfl
example : decode .shared 202 [4096, 9, 2, 0] = none := rfl
example : decode .shared 202 [4096, 256, 2, 0] = none := rfl
example : decode .shared 202 [4096, 0, 2, 4] = none := rfl
example : decode .shared 202 [4096, 0, 2] = none := rfl
example : decode .shared 202 [4098, 0, 2, 0] = none := rfl

example : lowBytes 0xdeadbeef12345678 = [0x78, 0x56, 0x34, 0x12] := rfl
example : again.toInt = -11 ∧ intr.toInt = -4 := by decide

private def wait2 := Cmd.sys 202 [4096, 128, 2, 0]
private def wake1 := Cmd.sys 202 [4096, 129, 1, 0]
private def parked := Function.update Futex.empty false (.pending a)
private def selected := Futex.select parked a [false].toFinset

private theorem park :
    Step .processPrivate key mem Futex.empty false wait2 none (.wait false a 2 .pending) parked :=
  .park (v := 2) rfl rfl rfl rfl

private theorem wake :
    Step .processPrivate key mem parked true wake1 (some 1) (.wake true a 1 1) selected := by
  apply Step.wake (key := key) (n := 1) rfl rfl rfl [false] _ (.inl rfl)
  exact ⟨by decide, by decide, by simpa using (show Queued key parked a false from ⟨a, rfl, rfl⟩)⟩

example : Step .processPrivate key mem selected false .resume (some 0) (.resume false a .woken)
    (Function.update selected false .idle) := .selected rfl

example : Step .processPrivate key mem parked false .resume (some 0) (.resume false a .spurious)
    (Function.update parked false .idle) := .spurious rfl

private theorem interrupted :
    Step .processPrivate key mem parked false .resume (some intr) (.resume false a .spurious)
      (Function.update parked false .idle) := .interrupted rfl

-- A release already visible at comparison time gives an error, with no registration.
example : Step .processPrivate key (fun _ => some 0) Futex.empty false wait2 (some again)
    (.wait false a 2 .mismatch) Futex.empty :=
  .mismatch (v := 2) (bs := [0, 0, 0, 0]) rfl rfl rfl rfl (by decide)

example : Futex.Step mem parked (.wake true a 1 1) selected := by
  obtain ⟨_, _, _, _, hs⟩ := step_sound (fun h g => Option.some.inj (h.trans g.symm)) wake
  exact hs

open Silmaril.Sail.BitVec (Atom w32 w64 word)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics

private def env : Env Atom :=
  Semantics.extend (Semantics.extend (fun _ => .unit) (word (w := w32) 2)) (word (w := w64) 4096)

example : Tm.Eval (instr .processPrivate false) env (invoke .wait)
    [.wait false a 2 .pending, .resume false a .spurious] (word (w := w64) intr) [] := by
  apply (eval_iff ..).mpr
  exact ⟨⟨.wait, a, 2⟩, _, intr, rfl, completed_resume rfl park interrupted, rfl, rfl⟩

example (r : Reg) : ¬ Completed false ⟨.wait, a, 2⟩ [.wait false a 2 .pending] r := by
  intro h
  cases h

-- A test driver records the most recent ABI reply and always offers private ticks.
open V2.X86 (x86Interface)
open Silmaril.X86.MemoryModel.Tso (XState)

private def driver : Control.Program (Extension.sum x86Interface interface) Bool (Option Reg) where
  silent q _ q' := q' = q
  issue _ _
    | .inl _, _, _ => False
    | .inr _, v, q' => q' = v

private def sc := run (Futex.scModel Bool) id .processPrivate key driver

private theorem scPark : sc.Tr (none, mem, Futex.empty)
    (.effect false (.inr (.wait false a 2 .pending))) (none, mem, parked) :=
  ⟨⟨.inr wait2, none, rfl, park, rfl⟩, trivial⟩

private theorem scWake : sc.Tr (none, mem, parked)
    (.effect true (.inr (.wake true a 1 1))) (some 1, mem, selected) :=
  ⟨⟨.inr wake1, some 1, rfl, wake, rfl⟩, trivial⟩

private theorem scFinish : sc.Tr (some 1, mem, selected)
    (.effect false (.inr (.resume false a .woken)))
    (some 0, mem, Function.update selected false .idle) :=
  ⟨⟨.inr .resume, some 0, rfl, .selected rfl, rfl⟩, trivial⟩

example : (Futex.run (Futex.scModel Bool) id (translate .processPrivate driver)).MTr
    (none, mem, Futex.empty)
    [.effect false (.inr (.wait false a 2 .pending)), .effect true (.inr (.wake true a 1 1)),
      .effect false (.inr (.resume false a .woken))]
    (some 0, mem, Function.update selected false .idle) :=
  run_finite (key := key) (fun h g => Option.some.inj (h.trans g.symm))
    (.stepL scPark (.stepL scWake (.stepL scFinish .refl)))

example (s : XState Bool) (y) :
    ¬ (run (Futex.tsoModel Bool) XState.memory .processPrivate key driver).Tr
      (none, s, parked) (.silent false) y :=
  blocked_silent (by change Futex.Status.pending a ≠ .idle; decide)

example (s : RA.State Bool) (y) :
    ¬ (run (Futex.raModel Bool) RA.finalMem .processPrivate key driver).Tr
      (none, s, selected) (.silent false) y :=
  blocked_silent (by change Futex.Status.selected a ≠ .idle; decide)

end Silmaril.Machine.MemInterface.V2.Sail.FutexABI
