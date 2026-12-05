module

public import Silmaril.Elf.Link.Storeld.SysLoader.ExampleDefs
public import Silmaril.Elf.Link.Storeld.SysLoader.Thms
public import Silmaril.Elf.Link.Storeld.Example.Thms
public import Silmaril.Elf.Link.Storeld.SysLoader.Sha256
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.ExampleRun

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example

open Silmaril.Elf.Link
open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Elf.Link.Storeld.SysLoader.Example
open Silmaril.Elf.Link.Dyn.Proc (Ghost PState)
open Silmaril.Process (Memory)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (SameMemoryAt)
open Silmaril.Machine.Execution (run)
open Silmaril.X86 (MState)

private theorem stack_bytes (index : Nat) (bound : index < 8) :
    initial.mem.bytes.get? (initialSP.toNat + index) =
      (Silmaril.X86.Ext.leBytes returnPC 8)[index]? := by
  have hstack : initialSP.toNat + index < 0xa00000 := by
    change 0x900008 + index < 0xa00000
    omega
  have pathOutside (i : closure.Index) : initialSP.toNat + index < (place i).path.toNat := by
    have hi : i.val < 3 := i.isLt
    have ha : (place i).path.toNat = 0xa00000 + 4096 * i.val := by
      change (0xa00000 + (4096 * i.val) % 2 ^ 64) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (show 4096 * i.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha]
    omega
  let a := initialSP.toNat + index
  let stack := Memory.install ∅ initialSP.toNat (Silmaril.X86.Ext.leBytes returnPC 8)
  let write := fun (backing : Silmaril.Process.ByteMemory) (i : closure.Index) =>
    let name : Fs.Path := (closure.node i).image.name
    Memory.install backing (place i).path.toNat (name ++ [0])
  have preserve (xs : List closure.Index) (mem : Silmaril.Process.ByteMemory) :
      (xs.foldl write mem).get? a = mem.get? a := by
    induction xs generalizing mem with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      exact Memory.install_outside _ _ _ a (.inl (pathOutside x))
  change (Memory.install ((List.finRange closure.nodes.size).foldl write stack) 0xa03000
    (List.replicate 144 0)).get? a = _
  rw [Memory.install_outside _ _ _ _ (.inl (show a < 0xa03000 by omega)), preserve]
  have hi : index < (Silmaril.X86.Ext.leBytes returnPC 8).length := by simpa using bound
  rw [List.getElem?_eq_getElem hi]
  exact Memory.install_get _ _ _ _ hi

theorem execution_of_loaded {out : State} (core : Silmaril.X86.State) (ghost : Ghost)
    (pc : core.rip = rootBase + BitVec.ofNat 64 codeOffset) (sp : core.read .rsp = initialSP)
    (loaded : StoreldLoaded closure ⟨core, out.mem⟩)
    (frame : ∀ a, returnFrame a → SameMemoryAt initial.mem out.mem a) :
    ∃ (n : Nat) (t : PState), run Silmaril.X86.Open9.step n ⟨core, out.mem⟩ = some t.m ∧
      returnedSeven t ∧ counterValue t = some 1 ∧ StoreldResident closure t.m ∧
      (closure.separation components).Inv t := by
  refine Silmaril.Elf.Link.Storeld.Example.execution (s := ⟨⟨core, out.mem⟩, ghost⟩) loaded pc ⟨sp, ?_⟩
  change out.mem.readWith .read initialSP.toNat 8 = _
  rw [← Silmaril.X86.Ext.length_leBytes returnPC 8]
  apply Memory.readWith_eq
  · rw [Memory.Permitted, Memory.checkSpan_iff, Silmaril.X86.Ext.length_leBytes]
    refine ⟨by decide, by decide, fun k hk => ?_⟩
    rw [(frame (initialSP.toNat + k) (by unfold returnFrame; omega)).2]
    have hb : 0x900000 ≤ initialSP.toNat + k ∧ initialSP.toNat + k < 0x901000 := by
      change 0x900000 ≤ 0x900008 + k ∧ 0x900008 + k < 0x901000
      omega
    simp [initial, initialMemory, Memory.permits, Silmaril.Process.Region.Contains,
      Silmaril.Process.Permissions.allows, hb]
  · intro k hk
    have small : k < 8 := by simpa using hk
    rw [(frame (initialSP.toNat + k) (by unfold returnFrame; omega)).1,
      stack_bytes k small, List.getElem?_eq_getElem hk]

theorem execution_of_run {digest : DigestFn} {effects : List SyscallEffect} {out : State}
    (core : Silmaril.X86.State) (ghost : Ghost) (schedule : Schedule)
    (pc : core.rip = rootBase + BitVec.ofNat 64 codeOffset) (sp : core.read .rsp = initialSP)
    (loadedRun : Run digest (plan schedule closure upstreamOrder place) effects initial out)
    (cert : TraceCertificate closure effects returnFrame) :
    StoreldLoaded closure ⟨core, out.mem⟩ ∧ out.model.fsys.image = filesystem ∧
      ∃ (n : Nat) (t : PState), run Silmaril.X86.Open9.step n ⟨core, out.mem⟩ = some t.m ∧ returnedSeven t ∧
        counterValue t = some 1 ∧ StoreldResident closure t.m ∧ (closure.separation components).Inv t := by
  obtain ⟨loaded, frame, fs⟩ :=
    loaded_of_run core closure_valid schedule upstreamOrder place loadedRun cert
  exact ⟨loaded, fs, execution_of_loaded core ghost pc sp loaded frame⟩

private theorem order_covers : PlanOrder .upstream closure upstreamOrder := by
  intro _
  refine ⟨by decide, fun i => ?_⟩
  rcases index_cases i with rfl | rfl | rfl <;> decide

theorem execution_from_fs (core : Silmaril.X86.State) (ghost : Ghost)
    (pc : core.rip = rootBase + BitVec.ofNat 64 codeOffset) (sp : core.read .rsp = initialSP) :
    ∃ effects out, Run sha256 (plan .upstream closure upstreamOrder place) effects initial out ∧
      StoreldLoaded closure ⟨core, out.mem⟩ ∧ out.model.fsys.image = filesystem ∧
      ∃ (n : Nat) (t : PState), run Silmaril.X86.Open9.step n ⟨core, out.mem⟩ = some t.m ∧
        returnedSeven t ∧ counterValue t = some 1 ∧ StoreldResident closure t.m ∧
        (closure.separation components).Inv t := by
  obtain ⟨effects, out, loader⟩ := exists_run
  obtain ⟨loaded, frame, files⟩ := Silmaril.Elf.Link.Storeld.SysLoader.plan_sound core closure_valid
    files_present .upstream upstreamOrder place fixture_placement order_covers loader
  exact ⟨effects, out, loader, loaded, files, execution_of_loaded core ghost pc sp loaded (fun a h => frame a (.inl h))⟩

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Example
