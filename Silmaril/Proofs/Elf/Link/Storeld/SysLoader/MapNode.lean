module

public import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.MapLoad
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Layout
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.CallEffects
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Filesystem
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Sound

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Process (Memory addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines

private theorem alloc_bound (fds : List (Word × FdEntry)) :
    (allocFd fds).toNat ≤ 4096 := by
  have aux (fuel : Nat) (candidate : Word) :
      (allocFdAux fds candidate fuel).toNat ≤ candidate.toNat + fuel := by
    induction fuel generalizing candidate with
    | zero => simp [allocFdAux]
    | succ fuel ih =>
      simp only [allocFdAux]
      split
      · omega
      · have h := ih (candidate + 1)
        simp only [BitVec.toNat_add] at h
        have := Nat.mod_le (candidate.toNat + (1 : Word).toNat) (2 ^ 64)
        change (candidate.toNat + 1) % 2 ^ 64 ≤ candidate.toNat + 1 at this
        change (allocFdAux fds (candidate + 1) fuel).toNat ≤
          (candidate.toNat + 1) % 2 ^ 64 + fuel at h
        omega
  exact aux 4096 0

private theorem open_fd32 (fds : List (Word × FdEntry)) : fd32 (allocFd fds) = allocFd fds := by
  have h := alloc_bound fds
  unfold fd32 abiLow32 uns
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  apply BitVec.eq_of_toNat_eq
  exact zw_nat (allocFd fds).isLt

private theorem fd_insert (fds : List (Word × FdEntry)) (fd : Word) (entry : FdEntry) :
    fdLookup (fdInsert fds fd entry) fd = some entry := by
  simp [fdLookup, fdInsert]

private theorem loads_walk {digest : DigestFn} {node : Node} {fd : Word} {ps : List Phdr}
    {s out : State} {es : List SyscallEffect}
    (valid : node.image.Valid node.file) (members : ∀ p ∈ ps, p ∈ node.image.loads)
    (pair : ps.Pairwise loadPagesApart)
    (bounded : node.base.toNat + node.image.maxEnd ≤ addressLimit)
    (file64 : node.file.len < 2 ^ 64)
    (desc : ∃ pos, fdLookup s.model.fds (fd32 fd) = some (.file node.image.name pos))
    (file : Fs.lookup s.model.fsys.image node.image.name = some node.file.bytes.toList)
    (trace : Run digest (ps.flatMap (mapLoad node.base fd)) es s out) :
    (∀ e ∈ es, ∃ p ∈ ps, EffectWithin e (node.base.toNat + pageDown p.vaddr)
      (node.base.toNat + pageUp (p.vaddr + p.memsz))) ∧ out.model.fds = s.model.fds ∧
      ∀ p ∈ ps, SegmentPermissions out.mem node.base p ∧ SegmentBytes out.mem node.base node.file p := by
  have span (p : Phdr) (hp : p ∈ node.image.loads) :
      node.base.toNat + pageUp (p.vaddr + p.memsz) ≤ addressLimit := by
    have := load_end hp
    omega
  have image64 : node.image.maxEnd < 2 ^ 64 := valid.2.2.1
  induction ps generalizing es s with
  | nil => cases trace; exact ⟨by simp, rfl, by simp⟩
  | cons p ps ih =>
    simp only [List.flatMap_cons] at trace
    obtain ⟨here, tail, mid, rfl, load, rest⟩ := run_split _ trace
    have hp := members p (by simp)
    obtain ⟨within, fds, perms, bytes⟩ := map_load desc file (valid.1 p hp) file64
      ((load_end hp).trans_lt image64) (span p hp) load
    obtain ⟨restWithin, restFds, restObs⟩ := ih
      (fun q hq => members q (List.mem_cons_of_mem _ hq)) (List.pairwise_cons.mp pair).2
      (by rwa [fds]) (by rwa [run_filesystem load]) rest
    refine ⟨?_, restFds.trans fds, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨p, by simp, within _ he⟩
      · obtain ⟨q, hq, frame⟩ := restWithin _ he
        exact ⟨q, List.mem_cons_of_mem _ hq, frame⟩
    · intro q hq
      rcases List.mem_cons.mp hq with eq | hq
      · subst q
        have same (v : Nat) (low : p.vaddr ≤ v) (high : v < p.vaddr + p.memsz) :
            SameMemoryAt mid.mem out.mem (node.base.toNat + v) := by
          apply run_frame rest
          intro e he
          obtain ⟨q, hq, h⟩ := restWithin e he
          have disjoint := (List.pairwise_cons.mp pair).1 q hq
          have := pageDown_le p.vaddr
          have := le_pageUp (p.vaddr + p.memsz)
          unfold loadPagesApart at disjoint
          exact h.frame (span q (members q (List.mem_cons_of_mem _ hq))) (by omega)
        refine ⟨?_, ?_⟩
        · intro v low high
          have h := same v low high
          obtain ⟨r, w, x⟩ := perms v low high
          exact ⟨(h.2 .read).trans r, (h.2 .write).trans w, (h.2 .execute).trans x⟩
        · intro v low high
          exact (same v low high).1.trans (bytes v low high)
      · exact restObs q hq

def cleared {c : Closure} (i : c.Index) (keep : Nat → Prop) (a : Nat) : Prop :=
  keep a ∨ ∃ j, j ≠ i ∧ c.InSpan j a

theorem map_node {digest : DigestFn} {c : Closure} {i : c.Index}
    {schedule : Schedule} {place : c.Index → Placement} {keep : Nat → Prop}
    {s out : State} {es : List SyscallEffect}
    (valid : c.Valid) (placement : PlanPlacement schedule c place keep)
    (file : FilesPresent c s.model)
    (trace : Run digest (mapNode schedule (c.node i) (place i)) es s out) :
    Framed (cleared i keep) es ∧
      ∀ p ∈ (c.node i).image.loads,
        SegmentPermissions out.mem (c.node i).base p ∧ SegmentBytes out.mem (c.node i).base (c.node i).file p := by
  let node := c.node i
  let p := place i
  let len := word node.file.len
  let size := if schedule = .topological then
    [Op.syscall (.fstat p.fd p.statbuf) 0, .statSize p.statbuf node.file.len]
    else [.syscall (.seekEnd p.fd) len]
  let probe := [Op.syscall (.mmap 0 len (zw PROT_READ) (zw MAP_PRIVATE) p.fd 0) p.probe,
    .probe p.probe node.file node.digest]
  let drop := Op.syscall (.munmap p.probe len) 0
  let reserve := Op.syscall
    (.mmap 0 (word node.image.maxEnd) 0 (zw (MAP_PRIVATE + MAP_ANONYMOUS)) mmapFdNone 0) node.base
  let segments := node.image.loads.flatMap (mapLoad node.base p.fd)
  let loads := reserve :: segments
  let afterProbe := if schedule = .topological then loads ++ [drop] else drop :: loads
  change Run digest ([Op.path p.path node.image.name, .syscall (.openat p.path
    (schedule == .topological)) p.fd] ++ size ++ probe ++ afterProbe ++ [.syscall (.close p.fd) 0])
    es s out at trace
  have disjoint (a : Nat) (ha : cleared i keep a) :
      a < node.base.toNat ∨ node.base.toNat + node.image.maxEnd ≤ a := by
    rcases ha with member | ⟨j, ne, span⟩
    · have none := placement.image i a member
      change ¬ (node.base.toNat ≤ a ∧ a < node.base.toNat + node.image.maxEnd) at none
      omega
    · exact span_outside valid ne span
  have scratch (a : Nat) (ha : cleared i keep a ∨ c.InSpan i a) : keep a ∨ ∃ j, c.InSpan j a := by
    rcases ha with (hk | ⟨j, _, h⟩) | h
    · exact .inl hk
    · exact .inr ⟨j, h⟩
    · exact .inr ⟨i, h⟩
  have original := file i
  cases trace with
  | cons path next =>
    cases path with
    | path read =>
      cases next with
      | cons opening next =>
        rename_i openEffect _ openState
        have opened : ∃ pos, fdLookup openState.model.fds p.fd = some (.file node.image.name pos) := by
          cases opening with
          | syscall ok ret positive =>
            have path := store_path (i := (Call.openat p.path (schedule == .topological)).input s.mem) (schedule == .topological) read (placement.storePath i).1
              (placement.storePath i).2
            obtain ⟨_, model, _⟩ := opened_file path original ok (by rwa [ret])
            rw [model, ret]
            exact ⟨0, fd_insert _ _ _⟩
        have narrow : fd32 p.fd = p.fd := by
          cases opening with
          | syscall ok ret positive =>
            have path := store_path (i := (Call.openat p.path (schedule == .topological)).input s.mem) (schedule == .topological) read (placement.storePath i).1
              (placement.storePath i).2
            obtain ⟨_, _, eq⟩ := opened_file path original ok (by rwa [ret])
            rw [← ret, eq]
            exact open_fd32 _
        have openFrame : Framed (cleared i keep) [openEffect] := by
          cases opening with
          | syscall ok ret positive =>
            have path := store_path (i := (Call.openat p.path (schedule == .topological)).input s.mem) (schedule == .topological) read (placement.storePath i).1
              (placement.storePath i).2
            obtain ⟨eq, _, _⟩ := opened_file path original ok (by rwa [ret])
            rw [eq]
            apply Framed.of_within (lo := 0) (hi := 0)
            · constructor <;> simp [mkEffect, SyscallEffect.withCopyins]
            · omega
            · exact fun a _ => .inr (Nat.zero_le a)
        change Run digest (((size ++ probe) ++ afterProbe) ++ [.syscall (.close p.fd) 0]) _ _ _ at next
        simp only [List.append_assoc] at next
        obtain ⟨prefixEs, restEs, sized, rfl, sizeRun, rest⟩ := run_split size next
        have fileAtStart : Fs.lookup openState.model.fsys.image node.image.name = some node.file.bytes.toList := by
          rw [run_filesystem (.cons opening (.nil _))]
          exact original
        have sizedFacts :
            Framed (cleared i keep) prefixEs ∧
            ∃ pos, fdLookup sized.model.fds p.fd = some (.file node.image.name pos) := by
          obtain ⟨pos, desc⟩ := opened
          cases schedule with
          | upstream =>
            change Run digest [.syscall (.seekEnd p.fd) len] _ _ _ at sizeRun
            obtain ⟨_, rfl, seek⟩ := run_one sizeRun
            cases seek with
            | syscall ok ret positive =>
              obtain ⟨eq, model⟩ := sought desc ok (by rwa [ret])
              rw [eq, model]
              exact ⟨Framed.empty_effect _ _, _, fd_insert _ _ _⟩
          | topological =>
            change Run digest [.syscall (.fstat p.fd p.statbuf) 0, .statSize p.statbuf node.file.len] _ _ _ at sizeRun
            cases sizeRun with
            | cons stat check =>
              obtain ⟨_, rfl, last⟩ := run_one check
              cases last with
              | statSize =>
                cases stat with
                | syscall ok ret positive =>
                  obtain ⟨bs, len, bound, rfl, fds⟩ := stated desc fileAtStart ok (by rwa [ret])
                  refine ⟨(Framed.of_within (within_store _ _) bound ?_).append
                    (Framed.empty_effect _ _), pos, fds ▸ desc⟩
                  intro a ha
                  have hd := placement.stat rfl i a (scratch a (.inl ha))
                  change apart a 1 p.statbuf.toNat STAT_SIZE_X86.toNat at hd
                  unfold apart at hd
                  omega
        obtain ⟨probeEs, restEs, probed, rfl, probeRun, rest⟩ := run_split probe rest
        have probeFacts :
            Framed (fun a => cleared i keep a ∨ c.InSpan i a) probeEs ∧ node.file.len < 2 ^ 64 ∧
            (p.probe.toNat + pageUp node.file.len ≤ addressLimit ∧ pageUp node.file.len < 2 ^ 64) ∧
            ∃ pos, fdLookup probed.model.fds (fd32 p.fd) = some (.file node.image.name pos) := by
          obtain ⟨pos, desc⟩ := sizedFacts.2
          have hfile : Fs.lookup sized.model.fsys.image node.image.name = some node.file.bytes.toList := by
            rw [run_filesystem sizeRun]
            exact fileAtStart
          dsimp only [probe] at probeRun
          cases probeRun with
          | cons mapping check =>
            obtain ⟨_, rfl, readProbe⟩ := run_one check
            cases readProbe with
            | probe read _ _ _ =>
              cases mapping with
              | syscall ok ret positive =>
                obtain ⟨bounds, _, effect, model⟩ :=
                  file_mapping false (narrow.symm ▸ desc) hfile ok (by rwa [ret])
                rw [ret] at bounds effect model
                have positiveProbe : 0 < p.probe.toNat := by
                  have h := bounds.2.2.1
                  unfold uns at h
                  omega
                have readBound := Memory.readWith_bound read
                have len64 : node.file.len < 2 ^ 64 := by
                  change p.probe.toNat + node.file.len ≤ 2 ^ 64 at readBound
                  omega
                have nEq : pageRoundUp (uns len) = (pageUp node.file.len : Int) := by
                  rw [round_nat, word_nat len64]
                rw [nEq] at bounds effect
                have hi : p.probe.toNat + pageUp node.file.len ≤ addressLimit := by
                  have h := bounds.2.2.2.2.2
                  unfold uns twoPow64 at h
                  change p.probe.toNat + pageUp node.file.len ≤ 2 ^ 64
                  omega
                have nw : (zw (pageUp node.file.len : Int)).toNat = pageUp node.file.len :=
                  zw_nat (by change p.probe.toNat + pageUp node.file.len ≤ 2 ^ 64 at hi; omega)
                rw [effect]
                refine ⟨(Framed.of_within (within_map _ _ _ _ ?_) ?_ ?_).append
                  (Framed.empty_effect _ _), len64, ⟨hi, by change p.probe.toNat + pageUp node.file.len ≤ 2 ^ 64 at hi; omega⟩, pos, ?_⟩
                · rw [nw]; apply List.length_take_le
                · simpa only [nw] using hi
                · intro a ha
                  have hd := placement.probe i a (scratch a ha)
                  change apart a 1 p.probe.toNat (pageUp node.file.len) at hd
                  unfold apart at hd
                  rw [nw]
                  omega
                · rw [model, narrow]
                  exact desc
        have fileProbed : Fs.lookup probed.model.fsys.image node.image.name = some node.file.bytes.toList := by
          rw [run_filesystem probeRun, run_filesystem sizeRun]
          exact fileAtStart
        have dropFacts {first last : State} {effects : List SyscallEffect}
            (run : Run digest [drop] effects first last) :
            Framed (fun a => cleared i keep a ∨ c.InSpan i a) effects ∧ last.model.fds = first.model.fds := by
          dsimp only [drop] at run
          obtain ⟨e, rfl, step⟩ := run_one run
          cases step with
          | syscall ok ret positive =>
            obtain ⟨eq, fds⟩ := unmapped ok (by rwa [ret])
            refine ⟨?_, fds⟩
            rcases eq with rfl | rfl
            · exact Framed.empty_effect _ _
            have nEq : (zw (pageRoundUp (uns len))).toNat = pageUp node.file.len :=
              round_word probeFacts.2.2.1.2
            refine Framed.of_within (within_unmap _ _ _) (by simpa only [nEq] using probeFacts.2.2.1.1) ?_
            intro a ha
            have hd := placement.probe i a (scratch a ha)
            change apart a 1 p.probe.toNat (pageUp node.file.len) at hd
            unfold apart at hd
            rw [nEq]
            omega
        have mappedFacts {first last : State} {effects : List SyscallEffect}
            (desc : ∃ pos, fdLookup first.model.fds (fd32 p.fd) = some (.file node.image.name pos))
            (file : Fs.lookup first.model.fsys.image node.image.name = some node.file.bytes.toList)
            (run : Run digest loads effects first last) :
            Framed (cleared i keep) effects ∧ ∀ ph ∈ node.image.loads,
              SegmentPermissions last.mem node.base ph ∧ SegmentBytes last.mem node.base node.file ph := by
          dsimp only [loads, reserve] at run
          cases run with
          | cons reservationStep loadRun =>
            cases reservationStep with
            | syscall ok ret positive =>
              rename_i effect _ next events
              obtain ⟨eq, fds⟩ := reservation ok (by rwa [ret])
              have imValid := valid.checked i
              have bound := valid.bounded i
              have rounded := round_aligned imValid.2.2.1 (maxEnd_aligned node.image)
              have reserveFrame : Framed (cleared i keep) [effect] := by
                rw [eq, ret, rounded]
                refine Framed.of_within (within_unmap _ _ _) ?_ ?_
                · change _ ≤ 2 ^ 64
                  rw [word_nat imValid.2.2.1]
                  exact bound
                · simpa only [word_nat imValid.2.2.1] using disjoint
              have hfile : Fs.lookup next.fsys.image node.image.name = some node.file.bytes.toList := by
                have eq := run_filesystem (digest := digest) (.cons (.syscall ok ret positive) (.nil _))
                rw [eq]
                exact file
              obtain ⟨within, _, obs⟩ := loads_walk imValid (fun _ h => h) imValid.2.1 bound
                probeFacts.2.1 (by rwa [fds]) hfile loadRun
              refine ⟨reserveFrame.append ?_, obs⟩
              intro e he
              obtain ⟨ph, hp, h⟩ := within e he
              have lift := h.mono (Nat.le_add_right _ _) (Nat.add_le_add_left (load_end hp) _)
              exact ⟨lift.linear bound, fun a ha => lift.frame bound (disjoint a ha)⟩
        obtain ⟨middleEs, closeEs, beforeClose, rfl, middle, closeRun⟩ := run_split afterProbe rest
        obtain ⟨closeE, rfl, closing⟩ := run_one closeRun
        have closeFacts : Framed (fun _ => True) [closeE] := by
          cases closing with
          | syscall ok ret positive =>
            rw [closed ok (by rwa [ret])]
            exact Framed.empty_effect _ _
        have middleFacts :
            Framed (cleared i keep) middleEs ∧ ∀ ph ∈ node.image.loads,
              SegmentPermissions beforeClose.mem node.base ph ∧
                SegmentBytes beforeClose.mem node.base node.file ph := by
          cases schedule with
          | topological =>
            change Run digest (loads ++ [drop]) _ _ _ at middle
            obtain ⟨a, b, mapped, rfl, maps, dropRun⟩ := run_split loads middle
            obtain ⟨mapFrame, obs⟩ := mappedFacts probeFacts.2.2.2 fileProbed maps
            have dropFrame := (dropFacts dropRun).1
            refine ⟨mapFrame.append (fun e he => ⟨(dropFrame e he).1,
              fun a ha => (dropFrame e he).2 a (.inl ha)⟩), ?_⟩
            intro ph hp
            obtain ⟨perms, bytes⟩ := obs ph hp
            have same (v : Nat) (lo : ph.vaddr ≤ v) (hi : v < ph.vaddr + ph.memsz) :=
              dropFrame.same dropRun (.inr (span_of_load (i := i) hp lo hi))
            refine ⟨?_, ?_⟩
            · intro v lo hi
              obtain ⟨r, w, x⟩ := perms v lo hi
              have h := same v lo hi
              exact ⟨(h.2 .read).trans r, (h.2 .write).trans w, (h.2 .execute).trans x⟩
            · intro v lo hi
              exact (same v lo hi).1.trans (bytes v lo hi)
          | upstream =>
            change Run digest ([drop] ++ loads) _ _ _ at middle
            obtain ⟨a, b, dropped, rfl, dropRun, maps⟩ := run_split [drop] middle
            obtain ⟨dropFrame, fds⟩ := dropFacts dropRun
            obtain ⟨mapFrame, obs⟩ := mappedFacts (by rw [fds]; exact probeFacts.2.2.2)
              (by rw [run_filesystem dropRun]; exact fileProbed) maps
            have dropFrame' : Framed (cleared i keep) a :=
              fun e he => ⟨(dropFrame e he).1, fun a ha => (dropFrame e he).2 a (.inl ha)⟩
            exact ⟨dropFrame'.append mapFrame, obs⟩
        have probeFrame : Framed (cleared i keep) probeEs :=
          fun e he => ⟨(probeFacts.1 e he).1, fun a ha => (probeFacts.1 e he).2 a (.inl ha)⟩
        have finalFrame : Framed (cleared i keep) [closeE] :=
          fun e he => ⟨(closeFacts e he).1, fun a _ => (closeFacts e he).2 a trivial⟩
        refine ⟨?_, ?_⟩
        · simpa only [List.singleton_append] using
            (Framed.empty_effect 0 (cleared i keep)).append
              (openFrame.append (sizedFacts.1.append (probeFrame.append (middleFacts.1.append finalFrame))))
        · intro ph hp
          obtain ⟨perms, bytes⟩ := middleFacts.2 ph hp
          have same (a : Nat) : SameMemoryAt beforeClose.mem out.mem a :=
            closeFacts.same (.cons closing (.nil _)) trivial
          refine ⟨?_, ?_⟩
          · intro v lo hi
            obtain ⟨r, w, x⟩ := perms v lo hi
            have h := same (node.base.toNat + v)
            exact ⟨(h.2 .read).trans r, (h.2 .write).trans w, (h.2 .execute).trans x⟩
          · intro v lo hi
            exact (same _).1.trans (bytes v lo hi)

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
