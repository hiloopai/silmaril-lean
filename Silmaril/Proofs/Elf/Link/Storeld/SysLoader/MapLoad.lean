module

public import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Observations
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.CallEffects
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Layout
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Filesystem
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Sound

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Process (Access Memory Permissions addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines
open Silmaril.X86.Link (Blob)

def SegmentPermissions (mem : Memory) (base : Word) (p : Phdr) : Prop :=
  ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    mem.permits .read (base.toNat + v) = true ∧
    mem.permits .write (base.toNat + v) = (p.flags == 6) ∧
    mem.permits .execute (base.toNat + v) = (p.flags == 5)

def SegmentBytes (mem : Memory) (base : Word) (file : Blob) (p : Phdr) : Prop :=
  ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    mem.bytes.get? (base.toNat + v) = some (fileByte file p v)

private theorem toNat_length {lo hi : Nat} (bound : hi < 2 ^ 64) :
    (word (hi - lo)).toNat = hi - lo := word_nat (by omega)

theorem anonymous_step {digest : DigestFn} {s out : State} {e : SyscallEffect}
    {base : Word} {lo hi : Nat} (lt : lo < hi) (bound : base.toNat + hi ≤ 2 ^ 64)
    (hi64 : hi < 2 ^ 64) (aligned : (hi - lo) % 4096 = 0)
    (step : Step digest (.syscall (.mmap (atOffset base lo) (word (hi - lo)) 3 50 mmapFdNone 0)
      (atOffset base lo)) s e out) :
    EffectWithin e (base.toNat + lo) (base.toNat + hi) ∧ out.model.fds = s.model.fds ∧
      ∀ v, lo ≤ v → v < hi →
        out.mem.bytes.get? (base.toNat + v) = some 0 ∧
        ∀ access : Access, out.mem.permits access (base.toNat + v) = (access != .execute) := by
  have addr := offset_nat (base := base) (v := lo) (by omega)
  have len := toNat_length (lo := lo) hi64
  cases step with
  | syscall ok ret positive =>
    have success : e.ret.toInt ≥ 0 := by rwa [ret]
    obtain ⟨rfl, fds⟩ := anonymous_rw ok success
    rw [round_aligned (by omega) aligned]
    have endEq : (atOffset base lo).toNat + (word (hi - lo)).toNat = base.toNat + hi := by
      rw [addr, len]
      omega
    refine ⟨?_, fds, ?_⟩
    · exact addr ▸ endEq ▸ within_zero (atOffset base lo) (word (hi - lo))
    · intro v hv hv'
      have address : base.toNat + v = (atOffset base lo).toNat + (v - lo) := by rw [addr]; omega
      have index : v - lo < (word (hi - lo)).toNat := by rw [len]; omega
      have limit : (atOffset base lo).toNat + (word (hi - lo)).toNat ≤ addressLimit :=
        endEq ▸ bound
      rw [address]
      exact ⟨zeroed_byte limit index, fun access => zeroed_permissions limit index access⟩

private theorem map_file_step {digest : DigestFn} {s out : State} {e : SyscallEffect}
    {base fd : Word} {node : Node} {p : Phdr} {pos : Word}
    (desc : fdLookup s.model.fds (fd32 fd) = some (.file node.image.name pos))
    (file : Fs.lookup s.model.fsys.image node.image.name = some node.file.bytes.toList)
    (valid : LoadValid node.file p) (hasFile : p.filesz ≠ 0) (file64 : node.file.len < 2 ^ 64)
    (hi64 : pageUp (p.vaddr + p.filesz) < 2 ^ 64)
    (bound : base.toNat + pageUp (p.vaddr + p.filesz) ≤ 2 ^ 64)
    (step : Step digest (.syscall (.mmap (atOffset base (pageDown p.vaddr))
      (word (pageUp (p.vaddr + p.filesz) - pageDown p.vaddr))
      (zw (if p.flags = 5 then PROT_READ + PROT_EXEC else PROT_READ + PROT_WRITE))
      (zw (MAP_PRIVATE + MAP_FIXED)) fd (word (p.off - (p.vaddr - pageDown p.vaddr))))
      (atOffset base (pageDown p.vaddr))) s e out) :
    EffectWithin e (base.toNat + pageDown p.vaddr) (base.toNat + pageUp (p.vaddr + p.filesz)) ∧
    out.model.fds = s.model.fds ∧
    (∀ access : Access, ∀ v, pageDown p.vaddr ≤ v → v < pageUp (p.vaddr + p.filesz) →
      out.mem.permits access (base.toNat + v) =
        (match access with | .read => true | .write => p.flags == 6 | .execute => p.flags == 5)) ∧
    ∀ v, p.vaddr ≤ v → v < p.vaddr + p.filesz →
      out.mem.bytes.get? (base.toNat + v) = some (fileByte node.file p v) := by
  let lo := pageDown p.vaddr
  let hi := pageUp (p.vaddr + p.filesz)
  have vlo : lo ≤ p.vaddr := pageDown_le _
  have vhi : p.vaddr + p.filesz ≤ hi := le_pageUp _
  have addr : (atOffset base lo).toNat = base.toNat + lo := offset_nat (by omega)
  have len : (word (hi - lo)).toNat = hi - lo := toNat_length hi64
  have modlo : lo % 4096 = 0 := pageDown_aligned _
  have modhi : hi % 4096 = 0 := pageUp_aligned _
  have rnd : zw (pageRoundUp (uns (word (hi - lo)))) = word (hi - lo) :=
    round_aligned (by omega) (by omega)
  have raw : (pageRoundUp (uns (word (hi - lo)))).toNat = hi - lo := by
    rw [round_nat, len, pageUp_eq_of_aligned (by omega)]
    simp
  have endEq : (atOffset base lo).toNat + (word (hi - lo)).toNat = base.toNat + hi := by
    rw [addr, len]
    omega
  cases step with
  | syscall ok ret positive =>
    have success : e.ret.toInt ≥ 0 := by rwa [ret]
    obtain ⟨_, _, effect, model⟩ := file_mapping true desc file ok success
    rw [ret, rnd, raw] at effect
    rw [ret, rnd] at model
    subst e
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← addr, ← endEq]
      exact within_map _ _ _ _ (by rw [len]; exact (List.length_take_le _ _))
    · rw [model]; rfl
    · intro access v low high
      have index : v - lo < (word (hi - lo)).toNat := by rw [len]; omega
      have address : base.toNat + v = (atOffset base lo).toNat + (v - lo) := by rw [addr]; omega
      rw [address, mapped_permissions (by rw [len]; exact List.length_take_le _ _)
        (endEq ▸ bound) index access]
      rcases valid.2.2.2 with ⟨flags, _⟩ | flags <;> cases access <;>
        simp [flags, loaderProt, Permissions.allows] <;> decide
    · intro v low high
      have h : p.off + (v - p.vaddr) < node.file.len := by
        have := valid.2.1
        omega
      have congruence : p.off % 4096 = p.vaddr % 4096 := valid.2.2.1.resolve_left hasFile
      have delta : p.vaddr - lo = p.vaddr % 4096 := by
        unfold lo pageDown Silmaril.Elf.Link.Storeld.pageSize
        omega
      have off : p.vaddr - lo ≤ p.off := by omega
      have off64 : p.off - (p.vaddr - lo) < 2 ^ 64 := by omega
      have index : v - lo < hi - lo := by omega
      have address : base.toNat + v = (atOffset base lo).toNat + (v - lo) := by rw [addr]; omega
      rw [address, mapped_byte (by rw [len]; exact List.length_take_le _ _)
        (endEq ▸ bound) (by rw [len]; exact index), List.getElem?_take_of_lt index,
        List.getElem?_drop, word_nat off64,
        show p.off - (p.vaddr - lo) + (v - lo) = p.off + (v - p.vaddr) by omega,
        blob_get _ h]
      simp [fileByte, high]

theorem map_load {digest : DigestFn} {node : Node} {fd : Word} {p : Phdr}
    {s out : State} {es : List SyscallEffect}
    (desc : ∃ pos, fdLookup s.model.fds (fd32 fd) = some (.file node.image.name pos))
    (file : Fs.lookup s.model.fsys.image node.image.name = some node.file.bytes.toList)
    (valid : LoadValid node.file p) (file64 : node.file.len < 2 ^ 64)
    (hi64 : pageUp (p.vaddr + p.memsz) < 2 ^ 64)
    (bound : node.base.toNat + pageUp (p.vaddr + p.memsz) ≤ addressLimit)
    (trace : Run digest (mapLoad node.base fd p) es s out) :
    (∀ e ∈ es, EffectWithin e (node.base.toNat + pageDown p.vaddr)
      (node.base.toNat + pageUp (p.vaddr + p.memsz))) ∧ out.model.fds = s.model.fds ∧
    SegmentPermissions out.mem node.base p ∧ SegmentBytes out.mem node.base node.file p := by
  let lo := pageDown p.vaddr
  let hi := pageUp (p.vaddr + p.memsz)
  let tailStart := p.vaddr + p.filesz
  let tailEnd := pageUp tailStart
  have lo_le := pageDown_le p.vaddr
  have hi_ge := le_pageUp (p.vaddr + p.memsz)
  have file_le := valid.1
  have start_le := le_pageUp tailStart
  have end_le : tailEnd ≤ hi := pageUp_mono (by omega)
  have lo_align : lo % 4096 = 0 := pageDown_aligned _
  have hi_align : hi % 4096 = 0 := pageUp_aligned _
  have end_align : tailEnd % 4096 = 0 := pageUp_aligned _
  have flags6 : p.flags ≠ 5 → p.flags = 6 := fun h =>
    valid.2.2.2.elim (fun hf => (h hf.1).elim) id
  change node.base.toNat + hi ≤ 2 ^ 64 at bound
  by_cases empty : p.memsz = 0
  · simp only [mapLoad, empty, ite_true] at trace
    cases trace
    exact ⟨by simp, rfl, fun _ _ h => by omega, fun _ _ h => by omega⟩
  have lo_hi : lo < hi := by omega
  by_cases anon : p.filesz = 0
  · have flags : p.flags = 6 := flags6 (fun h =>
      valid.2.2.2.elim (fun hf => by omega) (fun hf => by omega))
    simp only [mapLoad, empty, anon, flags, ite_false, ite_true] at trace
    obtain ⟨e, rfl, step⟩ := run_one trace
    obtain ⟨within, fds, observations⟩ := anonymous_step lo_hi bound hi64 (by omega) step
    refine ⟨by simpa using within, fds, ?_, ?_⟩
    · intro v lower upper
      have perms := (observations v (by omega) (by omega)).2
      exact ⟨perms .read, flags.symm ▸ perms .write, flags.symm ▸ perms .execute⟩
    · intro v lower upper
      have h : ¬ v < p.vaddr + p.filesz := by omega
      simpa [fileByte, h] using (observations v (by omega) (by omega)).1
  simp only [mapLoad, empty, anon, ite_false] at trace
  cases trace with
  | cons mmap rest =>
    rename_i mappedState
    obtain ⟨pos, desc⟩ := desc
    have tailEnd64 : tailEnd < 2 ^ 64 := end_le.trans_lt hi64
    have tailBound : node.base.toNat + tailEnd ≤ 2 ^ 64 := by omega
    obtain ⟨mapped, fds, perms, fileBytes⟩ := map_file_step desc file valid anon file64
      tailEnd64 tailBound mmap
    have mapWithin := mapped.mono (Nat.le_refl _) (by omega : node.base.toNat + tailEnd ≤ node.base.toNat + hi)
    let guard := p.flags = 6 ∧ p.filesz < p.memsz ∧ tailStart < tailEnd
    let tail := if guard then
      [Op.store (atOffset node.base tailStart) (List.replicate (tailEnd - tailStart) 0)] else []
    let bss := if tailEnd < hi then
      [Op.syscall (.mmap (atOffset node.base tailEnd) (word (hi - tailEnd))
        (zw (if p.flags = 5 then PROT_READ + PROT_EXEC else PROT_READ + PROT_WRITE))
        (zw (MAP_PRIVATE + MAP_FIXED + MAP_ANONYMOUS)) mmapFdNone 0) (atOffset node.base tailEnd)] else []
    obtain ⟨tailEs, bssEs, mid, rfl, tailRun, bssRun⟩ := run_split tail (ys := bss) rest
    have tailFacts :
        (∀ e ∈ tailEs, EffectWithin e (node.base.toNat + tailStart) (node.base.toNat + tailEnd)) ∧
        mid.model.fds = mappedState.model.fds ∧
        (∀ v, tailStart ≤ v → v < tailEnd → v < p.vaddr + p.memsz →
          mid.mem.bytes.get? (node.base.toNat + v) = some 0) ∧
        ∀ v, pageDown p.vaddr ≤ v → v < tailEnd → ∀ access : Access,
          mid.mem.permits access (node.base.toNat + v) =
            (match access with | .read => true | .write => p.flags == 6 | .execute => p.flags == 5) := by
      by_cases ht : guard
      · simp only [tail, ht, ite_true] at tailRun
        obtain ⟨_, rfl, step⟩ := run_one tailRun
        cases step with
        | store write =>
          have addr : (atOffset node.base tailStart).toNat = node.base.toNat + tailStart :=
            offset_nat (by have := ht.2.2; omega)
          refine ⟨?_, rfl, ?_, ?_⟩
          · simpa only [List.mem_singleton, forall_eq, addr, List.length_replicate,
              show node.base.toNat + tailStart + (tailEnd - tailStart) = node.base.toNat + tailEnd by omega]
              using within_store (atOffset node.base tailStart) (List.replicate (tailEnd - tailStart) 0)
          · intro v low high _
            have idx : v - tailStart < (List.replicate (tailEnd - tailStart) (0 : Byte)).length := by
              simp only [List.length_replicate]; omega
            have h := Memory.writeBytes_get write (v - tailStart) idx
            rwa [List.getElem_replicate, addr,
              show node.base.toNat + tailStart + (v - tailStart) = node.base.toNat + v by omega] at h
          · intro v low high access
            simpa only [Memory.permits, (Memory.writeBytes_writesOnly write).1] using
              perms access v low high
      · simp only [tail, ht, ite_false] at tailRun
        cases tailRun
        refine ⟨by simp, rfl, ?_, fun v low high access => perms access v low high⟩
        intro v low high used
        have flags : p.flags = 6 := flags6 (fun he => by
          rcases valid.2.2.2 with ⟨_, heq⟩ | h <;> omega)
        exact (ht ⟨flags, by omega, by omega⟩).elim
    have bssFacts :
        (∀ e ∈ bssEs, EffectWithin e (node.base.toNat + tailEnd) (node.base.toNat + hi)) ∧
        out.model.fds = mid.model.fds ∧
        ∀ v, tailEnd ≤ v → v < hi →
          out.mem.bytes.get? (node.base.toNat + v) = some 0 ∧
          ∀ access : Access, out.mem.permits access (node.base.toNat + v) = (access != .execute) := by
      by_cases hb : tailEnd < hi
      · have flags : p.flags = 6 := flags6 (fun he => by
          rcases valid.2.2.2 with ⟨_, heq⟩ | h
          · exact (Nat.ne_of_lt hb) (by simp [tailEnd, tailStart, hi, heq])
          · omega)
        simp only [bss, hb, flags, ite_true] at bssRun
        obtain ⟨e, rfl, step⟩ := run_one bssRun
        obtain ⟨within, obs⟩ := anonymous_step hb bound hi64 (by omega) step
        exact ⟨by simpa using within, obs⟩
      · simp only [bss, hb, ite_false] at bssRun
        cases bssRun
        exact ⟨by simp, rfl, fun _ _ hv => (hb (by omega)).elim⟩
    have tailBefore {v : Nat} (hv : v < tailStart) :
        SameMemoryAt mappedState.mem mid.mem (node.base.toNat + v) := by
      apply run_frame tailRun
      intro e he
      exact (tailFacts.1 e he).frame (show node.base.toNat + tailEnd ≤ addressLimit from tailBound) (.inl (by omega))
    have bssBefore {v : Nat} (hv : v < tailEnd) :
        SameMemoryAt mid.mem out.mem (node.base.toNat + v) := by
      apply run_frame bssRun
      intro e he
      exact (bssFacts.1 e he).frame bound (.inl (by omega))
    refine ⟨?_, bssFacts.2.1.trans (tailFacts.2.1.trans fds), ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact mapWithin
      rcases List.mem_append.mp he with ht | hb
      · exact (tailFacts.1 e ht).mono (by omega) (by omega)
      · exact (bssFacts.1 e hb).mono (by omega) (Nat.le_refl _)
    · intro v low high
      by_cases hv : v < tailEnd
      · have frame := bssBefore hv
        have got := tailFacts.2.2.2 v (by omega) hv
        exact ⟨(frame.2 .read).trans (got .read), (frame.2 .write).trans (got .write),
          (frame.2 .execute).trans (got .execute)⟩
      · have flags : p.flags = 6 := flags6 (fun he => by
          rcases valid.2.2.2 with ⟨_, heq⟩ | h
          · have : hi = tailEnd := by simp [tailEnd, tailStart, hi, heq]
            omega
          · omega)
        have got := (bssFacts.2.2 v (by omega) (by omega)).2
        exact ⟨got .read, flags.symm ▸ got .write, flags.symm ▸ got .execute⟩
    · intro v low high
      by_cases hv : v < tailStart
      · rw [(bssBefore (by omega)).1, (tailBefore hv).1]
        exact fileBytes v low hv
      have outside : ¬ v < p.vaddr + p.filesz := hv
      simp only [fileByte, outside, ite_false]
      by_cases ht : v < tailEnd
      · exact (bssBefore ht).1.trans (tailFacts.2.2.1 v (by omega) ht high)
      · exact (bssFacts.2.2 v (by omega) (by omega)).1

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
