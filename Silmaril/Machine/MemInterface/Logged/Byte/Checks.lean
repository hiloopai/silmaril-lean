module

import Silmaril.Machine.MemInterface.Logged.Byte.Thms
import Silmaril.Machine.MemInterface.V2.Sail.Interp

/-! Regressions for full replies, successful effects and stop boundaries. -/

namespace Silmaril.Machine.MemInterface.Logged.Byte

open Supported V2.Free
open Silmaril.X86.MemoryModel.Tso (Mem writeMem)

-- Reuse any deterministic V2 oracle, including its state updates on abort.
example {cfg : V2.Config} {S A : Type} (step : V2.Sail.MemStep cfg S)
    (p : FreeI (V2.interface cfg) A) (s : S) :
    let H : V2.StepCat.StepModel (V2.interface cfg) := ⟨S, fun st c => step c st⟩
    letI := step.toMonadInterface
    Prod.map id Prod.fst (run (instrument H) p (s, [])) =
      FreeI.interp (M := StateM S) p s :=
  run_erase ⟨S, fun st c => step c st⟩ p s []

private def heap : Mem
  | 0 => some 7
  | 1 => some 0
  | _ => none

private def program : FreeI ram (Outcome Access Unit) :=
  andThen (load 0) fun b =>
  andThen (store 1 b) fun _ =>
  andThen (load 2) fun _ =>
  store 1 99

private def readOk (a : BitVec 64) (b : UInt8) : Exchange ram :=
  ⟨read a, .ok ⟨fun _ => b, fun _ => false⟩⟩

private def log : List (Exchange ram) :=
  [readOk 0 7, ⟨write 1 7, .ok ()⟩, ⟨read 2, .error ()⟩]

private def result := run (instrument mapped) program (heap, [])

example : result = (.ok (.error (.read 2)), writeMem heap 1 [7], log) := rfl
example : result.2.1 1 = some 7 := rfl
example : Prod.map id Prod.fst result = run mapped program heap :=
  run_erase mapped program heap []

example : effects observe result.2.2 = {Access.read 0, Access.write 1} := by
  change {a | a ∈ [Access.read 0, Access.write 1]} = _
  ext a
  simp

example : run (instrument mapped) (store 2 9) (heap, []) =
    (.ok (.error (.write 2)), heap, [⟨write 2 9, .error ()⟩]) := rfl

example : observe ⟨write 2 9, .error ()⟩ = none := rfl

-- A client may recover from an abort. A same-value store still counts.
example :
    let p := FreeI.request (I := ram) (read 2) (fun _ => store 1 0)
    let z := run (instrument mapped) p (heap, [])
    z.1 = .ok (.ok ()) ∧ z.2.2.filterMap observe = [.write 1] := ⟨rfl, rfl⟩

-- UB also stops the suffix, but is a distinct result.
example : run (instrument mapped)
    (andThen (.ret .ub) (fun (_ : Unit) => store 1 99)) (heap, log) =
    (.ub, heap, log) := rfl

open V2.X86 Interleaving

-- A test policy lets the reader wait while the writer can still step.
private def wait (t : Bool) (_ : ram.Cmd) (m : Mem) : Prop := t = true ∧ m 1 = some 0

private def gated : Handler ram Bool Mem :=
  fun t c m r m' => ¬wait t c m ∧ mapped.step m c = (r, m')

example : Blocked gated wait true heap (load 1) :=
  ⟨⟨rfl, rfl⟩, fun ⟨_, _, h, _⟩ => h ⟨rfl, rfl⟩⟩

example :
    let m := writeMem heap 1 [7]
    gated false (write 1 7) heap (.ok ()) m ∧ gated true (read 1) m (readOk 1 7).2 m :=
  ⟨⟨by unfold wait; decide, rfl⟩, ⟨by unfold wait; decide, rfl⟩⟩

-- Scheduling is possible between two requests of one computation.
private def threads (t : Bool) : FreeI x86Interface (Outcome Access UInt8) :=
  translate (x86Interface.inclusion ordinary) <|
    if t then andThen (load 1) fun _ => load 1
    else andThen (store 1 7) fun _ => .ret (.ok (.ok 0))

private def schedule : List (Bool × Exchange x86Interface) :=
  [(true, ⟨(read 1).val, (readOk 1 0).2⟩),
   (false, ⟨(write 1 7).val, .ok ()⟩),
   (true, ⟨(read 1).val, (readOk 1 7).2⟩)]

private theorem interleaved :
    ∃ ps, Trace.Runs (Step (I := x86Interface) Bridge.scHandler)
      (threads, heap) schedule (ps, writeMem heap 1 [7]) ∧
      ps true = .ret (.ok (.ok 7)) := by
  let h₁ := read_sc true heap 1
  let h₂ := (write_sc_iff false heap 1 7).2 (by decide)
  let h₃ := read_sc true (writeMem heap 1 [7]) 1
  let p₁ := Function.update threads true (translate (x86Interface.inclusion ordinary) (load 1))
  let p₂ := Function.update p₁ false (.ret (.ok (.ok 0)))
  exact ⟨_, .cons (Step.reply (ps := threads) (t := true) rfl h₁)
    (.cons (Step.reply (ps := p₁) (t := false) rfl h₂)
      (.single (Step.reply (ps := p₂) (t := true) rfl h₃))), rfl⟩

open Silmaril.X86.MemoryModel.Tso (xembed)

example : ∃ ps, Trace.Runs (Step (I := x86Interface) Bridge.xTsoHandler)
    (threads, xembed heap) schedule (ps, xembed (writeMem heap 1 [7])) ∧
    ps true = .ret (.ok (.ok 7)) := by
  obtain ⟨ps, path, result⟩ := interleaved
  exact ⟨ps, sc_to_tso path, result⟩

end Silmaril.Machine.MemInterface.Logged.Byte
