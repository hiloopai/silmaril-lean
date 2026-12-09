module

public import Silmaril.Elf.Link.Storeld.Example.Defs
public import Silmaril.Elf.Link.Storeld.Example.Counter.Thms
public import Silmaril.Elf.Link.Storeld.Example.Leaf.Thms
public import Silmaril.Elf.Link.Storeld.Example.Root.Thms
public import Silmaril.Elf.Link.Storeld.Compose.Thms
public import Silmaril.Elf.Link.Storeld.Format.Thms

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Example

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.DynElf (nm)
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.Process (Memory addressLimit)
open Silmaril.X86
open Silmaril.Machine.Execution (run)

private theorem verified : ∀ i, (components i).Verified (closure.node i).file noScratch := by
  intro i
  fin_cases i
  · exact leaf_verified
  · exact counter_verified
  · exact root_verified

private theorem imports_match : closure.Matches components := by
  intro i imp member
  fin_cases i
  · have noImports : leafImage.imports = [] := by decide +kernel
    change imp ∈ leafImage.imports at member
    simp [noImports] at member
  · have imps : counterImage.imports = [counterStub.imported] := by decide +kernel
    change imp ∈ counterImage.imports at member
    rw [imps, List.mem_singleton] at member
    subst imp
    refine ⟨leafIndex, rfl, by decide, ?_, rfl⟩
    exact ⟨⟨0x200, 142, nm "result"⟩, by decide +kernel, rfl⟩
  · have imps : rootImage.imports = [rootStub.imported] := by decide +kernel
    change imp ∈ rootImage.imports at member
    rw [imps, List.mem_singleton] at member
    subst imp
    refine ⟨counterIndex, rfl, by decide, ?_, rfl⟩
    exact ⟨⟨0x200, 266, nm "increment"⟩, by decide +kernel, rfl⟩

theorem closure_valid : closure.Valid := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro i slot ref found
  fin_cases i
  · have refs : leafImage.refs = [] := by decide +kernel
    change leafImage.refs[slot]? = some ref at found
    simp [refs] at found
  · let expected : Ref :=
      ⟨leafDigest, 193, nm "/nix/store/00000000000000000000000000000000-silmaril-storeld-leaf"⟩
    have refs : counterImage.refs = [expected] := by decide +kernel
    change counterImage.refs[slot]? = some ref at found
    rw [refs] at found
    cases slot with
    | zero =>
      have eq : expected = ref := Option.some.inj found
      subst ref
      exact ⟨leafIndex, rfl, by decide, by decide +kernel, rfl⟩
    | succ k => simp at found
  · let expected : Ref :=
      ⟨counterDigest, 182, nm "/nix/store/00000000000000000000000000000000-silmaril-storeld-counter"⟩
    have refs : rootImage.refs = [expected] := by decide +kernel
    change rootImage.refs[slot]? = some ref at found
    rw [refs] at found
    cases slot with
    | zero =>
      have eq : expected = ref := Option.some.inj found
      subst ref
      exact ⟨counterIndex, rfl, by decide, by decide +kernel, rfl⟩
    | succ k => simp at found

private theorem initial_counter {s : PState} (loaded : StoreldLoaded closure s.m) :
    counterValue s = some 0 := by
  let p : Phdr := ⟨1, 6, 0x1000, 0x2000, 24, 32⟩
  have hp : p ∈ counterImage.loads := by decide +kernel
  have byte (k : Fin 8) :
      relocatedByte counterFile counterImage counterBase p (0x2000 + k.val) =
        (Ext.leBytes 0 8)[k.val]'(by simp) := by
    have targets : ([0x2008, 0x2010] : List Nat).find?
        (fun a => decide (a ≤ 0x2000 + k.val ∧ 0x2000 + k.val < a + 8)) = none := by
      have bound := k.isLt
      have l : ¬ (0x2008 ≤ 0x2000 + k.val) := by omega
      have r : ¬ (0x2010 ≤ 0x2000 + k.val) := by omega
      simp [l, r]
    rw [relocatedByte, counter_relr, targets]
    revert k
    decide +kernel
  have readAt : s.m.memory.readWith .read counterAddr.toNat (Ext.leBytes 0 8).length =
      some (Ext.leBytes 0 8) := by
    refine Memory.readWith_eq s.m.memory .read counterAddr.toNat (Ext.leBytes 0 8) ?_ ?_
    · rw [Ext.length_leBytes, Memory.Permitted, Memory.checkSpan_iff]
      refine ⟨by decide, by decide, fun k hk => ?_⟩
      have pk := (loaded.resident.images counterIndex).permissions p hp (0x2000 + k)
        (by change 0x2000 ≤ 0x2000 + k; omega)
        (by change 0x2000 + k < 0x2000 + 32; omega)
      have addr : counterBase.toNat + (0x2000 + k) = counterAddr.toNat + k := by
        change 0x500000 + (0x2000 + k) = 0x502000 + k
        omega
      rw [← addr]
      exact pk.1
    · intro k hk
      have bound : k < 8 := by simpa using hk
      have addr : counterBase.toNat + (0x2000 + k) = counterAddr.toNat + k := by
        change 0x500000 + (0x2000 + k) = 0x502000 + k
        omega
      have write : counterImage.writable p (0x2000 + k) = true := by
        have a : counterImage.relro = 0x1000 := by decide +kernel
        have sz : counterImage.header.relroSize = 0x1000 := by decide +kernel
        simp [Image.writable, Image.inRelro, a, sz, p]
      have val := loaded.data counterIndex p hp (0x2000 + k)
        (by change 0x2000 ≤ 0x2000 + k; omega)
        (by change 0x2000 + k < 0x2000 + 32; omega) write
      rw [← addr]
      exact val.trans (congrArg some (byte ⟨k, bound⟩))
  have readBytes : s.m.memory.readBytes counterAddr.toNat 8 = some (Ext.leBytes 0 8) := by
    simpa only [Memory.readBytes, Ext.length_leBytes] using readAt
  simp [counterValue, Ext.loadN, readBytes, Ext.leValue_leBytes]

theorem execution {s : PState} (loaded : StoreldLoaded closure s.m)
    (pc : s.m.core.rip = rootBase + BitVec.ofNat 64 codeOffset) (stack : stackReady s) :
    ∃ n t, run Open9.step n s.m = some t.m ∧ returnedSeven t ∧ counterValue t = some 1 ∧
      StoreldResident closure t.m ∧ (closure.separation components).Inv t := by
  have zero := initial_counter loaded
  have inv : closure.Invariants components s := by
    intro i
    fin_cases i
    · trivial
    · exact ⟨0, zero⟩
    · trivial
  have pre : ((components closure.root).exports (closure.node closure.root).image.entryOffset).Requires s := by
    exact ⟨by simpa [callInput] using stack.1, stack.2⟩
  obtain ⟨n, t, executed, post, resident, invariants, _⟩ :=
    closure.link_root verified imports_match (fun _ h => h.elim) loaded
      (Closure.separation_inv.mpr inv) (by decide +kernel) pc pre
  change returnedSeven t ∧ ∃ v, counterValue s = some v ∧ counterValue t = some (v + 1) at post
  obtain ⟨returned, v, old, new⟩ := post
  rw [zero] at old
  cases Option.some.inj old
  exact ⟨n, t, executed, returned, new, resident, Closure.separation_inv.mpr invariants⟩

end Silmaril.Proofs.Elf.Link.Storeld.Example
