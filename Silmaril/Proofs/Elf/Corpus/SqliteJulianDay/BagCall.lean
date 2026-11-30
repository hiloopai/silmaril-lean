module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Defs
import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Thms
import Silmaril.Elf.Region.Calls.Semantic.Thms
import Silmaril.X86.PureLeaf.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCall

open Silmaril.Elf.Corpus.SqliteJulianDay hiding Bound
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call
open Silmaril.Semantics.FunctionBag
open Silmaril.X86 (MState Word pushWord pushWord_state pushWord_eq_some pushWord_writesOnly
  pushWord_readBytes)
open Silmaril.X86.PureLeaf
open Silmaril.Process (Memory)

theorem siblings_valid (slot : Nat) (tailEffects : List Silmaril.X86.MemEvent.Event) :
    (siblings slot tailEffects).Valid := by
  simp [siblings, Shape.append, Shape.Valid, callImport, errorTail, leafShape, leafExport,
    leafIngress, caller, leaf, load]
  exact fun _ h => Or.inr (Or.inl h)

theorem flattened (slot : Nat) (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let w := link slot tailEffects
    w.flatten.imports = [errorTail tailEffects] ∧
    w.flatten.exports = [leafExport slot] ∧
    w.flatten.wires = [⟨caller, callSite, leaf⟩] ∧
    w.flatten.effects = (siblings slot tailEffects).effects := by
  simp [LinkWitness.flatten, LinkWitness.remaining, LinkWitness.resolve, link, binding,
    siblings, Shape.append, leafShape, leafIngress, leafExport, callImport, errorTail,
    Binding.wire, caller, leaf, callSite]

theorem placed_from_object {raw : Silmaril.Formats.ELF.Bytes} (bound : Bound raw) :
    placedFromObject raw = some callBytes.toArray := by
  obtain ⟨file, parsed, _, window, _, _⟩ := bound.2
  have patched : placedCall placement = some callBytes.toArray := (link 0 []).placed.2.2.2.2.1
  simpa [placedFromObject, parsed, window, placedCall] using patched

private theorem retire {raw : Silmaril.Formats.ELF.Bytes} {pre : MState} (bound : Bound raw) (ready : Ready raw pre) :
    ∃ next, CallerStep raw (stackSlot pre) caller pre [store (stackSlot pre)]
        (.openPort (callImport (stackSlot pre)).cut.name) next ∧
      Admitted placement.leafBase (stackSlot pre) continuation leaf next ∧
      next.core.read .rdi = pre.core.read .rdi ∧
      next.core.read .rsp = pre.core.read .rsp - 8#64 ∧
      Memory.WritesOnly pre.memory next.memory (stackSlot pre) 8 := by
  obtain ⟨bytes, placed, fetched⟩ := ready.callMapped
  have callMapped : pre.memory.fetchBytes callAddress 5 = some callBytes := by
    have eq : bytes = callBytes.toArray := Option.some.inj (placed.symm.trans (placed_from_object bound))
    simpa [eq] using fetched
  have decoded : Silmaril.X86.Ext.decode callBytes = some (.call displacement, 5) := by decide +kernel
  have pcNat : pre.core.rip.toNat = callAddress := by rw [ready.atCall]; rfl
  have ra : pre.core.rip + 5#64 = continuation := by rw [ready.atCall]; rfl
  have landed : pre.core.rip + 5#64 + displacement.signExtend 64 =
      BitVec.ofNat 64 placement.leafBase := by rw [ready.atCall]; decide +kernel
  obtain ⟨core, mem, push⟩ : ∃ core mem, pushWord pre.core pre.memory continuation =
      some (core, mem) := ⟨_, _, pushWord_eq_some ready.writable⟩
  let next : MState := ⟨{core with rip := BitVec.ofNat 64 placement.leafBase}, mem⟩
  have stepped : Silmaril.X86.Ext.step continuation pre = .retired next := by
    have h := Silmaril.Elf.Region.Calls.call_retirement (exit := continuation) (pcNat ▸ callMapped) decoded (ra ▸ push)
    simpa only [landed, next] using h.2
  have frame : Memory.WritesOnly pre.memory mem (stackSlot pre) 8 := pushWord_writesOnly push
  have stack : next.core.read .rsp = pre.core.read .rsp - 8#64 := by
    simp [next, pushWord_state push, Silmaril.X86.State.read_write_same]
  have stackNat : (next.core.read .rsp).toNat = stackSlot pre := congrArg BitVec.toNat stack
  have mapped : EntryMapped object placement.leafBase next := by
    refine ⟨by decide, rfl, ?_⟩
    intro offset length inside
    change offset + length ≤ 20 at inside
    change mem.readWith .execute (placement.leafBase + offset) length = _
    rw [Silmaril.X86.Memory.readWith_writesOnly frame .execute _ _]
    · exact ready.leafMapped offset length inside
    · have disjoint := ready.separate
      change placement.leafBase + offset + length ≤ stackSlot pre ∨
        stackSlot pre + 8 ≤ placement.leafBase + offset
      omega
  have call : CallReady next continuation := by
    refine ⟨?_, ?_, by decide, ?_⟩
    · rw [stackNat]; exact ready.aligned
    · rw [stackNat]; exact ready.stackFits
    · rw [stackNat]; exact pushWord_readBytes push ready.readable
  refine ⟨next, ⟨rfl, ready, rfl, stepped, rfl, rfl⟩,
    ⟨rfl, mapped, call, stackNat⟩, ?_, stack, frame⟩
  simp [next, pushWord_state push, Silmaril.X86.State.read_write_other]

private theorem returnStep {S E : Type} {step : Step S E}
    (onlyReturn : ∀ {f before trace move after}, step f before trace move after → move = .returned)
    {f before trace after} (run : Run step f before trace none after) :
    step f before trace .returned after := by
  cases run with
  | returned h => exact h
  | internal h _ => cases onlyReturn h

theorem linkedCut {raw : Silmaril.Formats.ELF.Bytes} {pre : MState}
    (bound : Bound raw) (ready : Ready raw pre) (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let slot := stackSlot pre
    let w := link slot tailEffects
    let trace := [store slot, load slot]
    ∃ final,
      Run (Step.Within w.flatten (w.wiredStep (assemblyStep raw slot))) caller pre trace none final ∧
      Run (Step.Within w.flatten (w.wiredStep (irStep raw slot))) caller pre trace none final ∧
      final.core.rip = continuation ∧ final.core.read .rsp = pre.core.read .rsp ∧
      final.core.read .rax = result (pre.core.read .rdi) ∧
      Memory.WritesOnly pre.memory final.memory slot 8 := by
  obtain ⟨next, native, admitted, arg, stack, frame⟩ := retire bound ready
  let slot := stackSlot pre
  let w := link slot tailEffects
  let asm := (assembly slot).step (MachineStep placement.leafBase slot continuation)
  let ir := (registerIR slot).step (IRStep continuation)
  obtain ⟨final, machineRun, irRun, value, memory⟩ := oneMember bound.1 admitted
  have machine := returnStep (step := asm) (fun ⟨_, _, _, _, h⟩ => h) machineRun
  have target := returnStep (step := Step.Within (leafShape slot) ir)
    (fun ⟨⟨_, _, _, h⟩, _⟩ => h) irRun
  have callAllowed : w.flatten.Allows caller (.internal callSite leaf) := by
    change ⟨caller, callSite, leaf⟩ ∈ w.flatten.wires
    rw [(flattened slot tailEffects).2.2.1]
    simp
  have leafAllowed : w.flatten.Allows leaf .returned := by
    change leaf ∈ [caller, leaf]
    simp
  have dispatch : w.dispatch (.openPort (callImport slot).cut.name) = .internal callSite leaf := by
    simp [w, LinkWitness.dispatch, LinkWitness.resolve, link, binding, Binding.wire, leafIngress,
      callImport]
  obtain ⟨_, finalEq, _, _⟩ := target.1
  refine ⟨final,
    .internal (first := [store slot]) (rest := [load slot])
      (site := callSite) (target := leaf) (middle := next) ?_ (.returned ?_),
    .internal (first := [store slot]) (rest := [load slot])
      (site := callSite) (target := leaf) (middle := next) ?_ (.returned ?_),
    ?_, ?_, value.trans (congrArg result arg), ?_⟩
  · exact ⟨⟨_, Or.inl native, dispatch⟩, callAllowed⟩
  · exact ⟨⟨_, Or.inr machine, rfl⟩, leafAllowed⟩
  · exact ⟨⟨_, Or.inl native, dispatch⟩, callAllowed⟩
  · exact ⟨⟨_, Or.inr target.1, rfl⟩, leafAllowed⟩
  · exact congrArg (·.core.rip) finalEq
  · rw [finalEq]
    simp [finishRegisters, stack]
  · rw [memory]
    exact frame

end Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCall
