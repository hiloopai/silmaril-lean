module

public import Silmaril.Elf.Link.Storeld.SysLoader.Replay
public import Silmaril.Process.LPS.LoaderMm.Thms
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Replay

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process (Access Memory addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines

private theorem write_observe {before after : Memory} {a : Word} {bs : List Byte}
    (h : before.writeBytes a.toNat bs = some after) (addr : Nat) :
    after.bytes.get? addr = byteEffect (mkEffect 0 [(a, bs)] []) addr (before.bytes.get? addr) := by
  change _ = overwriteAt a.toNat bs.length addr bs[addr - a.toNat]? (before.bytes.get? addr)
  unfold overwriteAt inside
  simp only [decide_eq_true_eq]
  split
  · rename_i bound
    have index : addr - a.toNat < bs.length := by omega
    have read := Memory.writeBytes_get h (addr - a.toNat) index
    rw [show a.toNat + (addr - a.toNat) = addr by omega] at read
    simpa only [List.getElem?_eq_getElem index] using read
  · have outside : addr < a.toNat ∨ a.toNat + bs.length ≤ addr := by omega
    exact (Memory.writeBytes_writesOnly h).2 addr outside

private theorem write_permits {before after : Memory} {a : Word} {bs : List Byte}
    (h : before.writeBytes a.toNat bs = some after) (access : Access) (addr : Nat) :
    after.permits access addr = before.permits access addr := by
  unfold Memory.permits
  rw [(Memory.writeBytes_writesOnly h).1]

theorem step_bytes {digest : DigestFn} {op : Op} {e : SyscallEffect} {s out : State}
    (step : Step digest op s e out) (linear : LinearEffect e) (addr : Nat) :
    out.mem.bytes.get? addr = byteEffect e addr (s.mem.bytes.get? addr) := by
  cases step with
  | syscall => exact effect_bytes _ _ _ linear
  | store h => exact write_observe h addr
  | relocate _ h => exact write_observe h addr
  | path | statSize | probe => rfl

theorem step_permissions {digest : DigestFn} {op : Op} {e : SyscallEffect} {s out : State}
    (step : Step digest op s e out) (linear : LinearEffect e) (access : Access) (addr : Nat) :
    out.mem.permits access addr = permissionsEffect e access addr (s.mem.permits access addr) := by
  cases step with
  | syscall => exact effect_permissions _ _ _ _ linear
  | store h => exact write_permits h access addr
  | relocate _ h => exact write_permits h access addr
  | path | statSize | probe => rfl

theorem run_bytes {digest : DigestFn} {ops : List Op} {es : List SyscallEffect} {s out : State}
    (run : Run digest ops es s out) (linear : ∀ e ∈ es, LinearEffect e) (addr : Nat) :
    out.mem.bytes.get? addr = bytesAt es addr (s.mem.bytes.get? addr) := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    rw [ih (fun e he => linear e (List.mem_cons_of_mem _ he)), step_bytes step (linear _ (by simp)) addr]
    rfl

theorem run_permissions {digest : DigestFn} {ops : List Op} {es : List SyscallEffect} {s out : State}
    (run : Run digest ops es s out) (linear : ∀ e ∈ es, LinearEffect e) (access : Access) (addr : Nat) :
    out.mem.permits access addr = permissionsAt es access addr (s.mem.permits access addr) := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    rw [ih (fun e he => linear e (List.mem_cons_of_mem _ he)),
      step_permissions step (linear _ (by simp)) access addr]
    rfl

private theorem write_frame {before after : Memory} {a : Word} {bs : List Byte}
    (h : before.writeBytes a.toNat bs = some after) (addr : Nat)
    (frame : MemoryEffectFrame (mkEffect 0 [(a, bs)] []) addr) : SameMemoryAt before after addr := by
  refine ⟨(Memory.writeBytes_writesOnly h).2 addr ?_, fun access => write_permits h access addr⟩
  by_contra inside
  have nowrap := (Memory.checkSpan_iff _ _ _ _).mp (Memory.writeBytes_permitted h)
  have lt : addr < 2 ^ 64 := by
    have bound := nowrap.2.1
    unfold addressLimit at bound
    omega
  have small : addr - a.toNat < bs.length := by omega
  have ne := frame.writes (a, bs) (by simp [mkEffect]) (addr - a.toNat) small
  have he : a.toNat + (addr - a.toNat) = addr := by omega
  exact ne (by rw [he, Nat.mod_eq_of_lt lt])

private theorem step_frame {digest : DigestFn} {op : Op} {e : SyscallEffect} {s out : State}
    (step : Step digest op s e out) (addr : Nat) (frame : MemoryEffectFrame e addr) :
    SameMemoryAt s.mem out.mem addr := by
  cases step with
  | syscall => exact applyMemoryEffect_frame _ _ _ frame
  | store h => exact write_frame h addr frame
  | relocate _ h => exact write_frame h addr frame
  | path | statSize | probe => exact .refl _ _

theorem run_frame {digest : DigestFn} {ops : List Op} {es : List SyscallEffect} {s out : State}
    (run : Run digest ops es s out) (addr : Nat) (frame : ∀ e ∈ es, MemoryEffectFrame e addr) :
    SameMemoryAt s.mem out.mem addr := by
  induction run with
  | nil => exact .refl _ _
  | cons step _ ih =>
    exact (step_frame step addr (frame _ (by simp))).trans (ih fun e he => frame e (List.mem_cons_of_mem _ he))

private theorem maxEnd_member {p : Silmaril.Elf.Link.DynElf.Elf.Phdr} {loads : List Silmaril.Elf.Link.DynElf.Elf.Phdr}
    (member : p ∈ loads) (init : Nat := 0) :
    p.vaddr + p.memsz ≤ loads.foldl (fun acc ph => max acc (pageUp (ph.vaddr + ph.memsz))) init := by
  let f := fun (acc : Nat) (ph : Silmaril.Elf.Link.DynElf.Elf.Phdr) => max acc (pageUp (ph.vaddr + ph.memsz))
  have monotone (xs : List Silmaril.Elf.Link.DynElf.Elf.Phdr) (a : Nat) : a ≤ xs.foldl f a := by
    induction xs generalizing a with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact (Nat.le_max_left a _).trans (ih (f a x))
  induction loads generalizing init with
  | nil => simp at member
  | cons q qs ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · have round : p.vaddr + p.memsz ≤ pageUp (p.vaddr + p.memsz) := by
        simp only [pageUp, pageDown, Silmaril.Elf.Link.Storeld.pageSize]
        omega
      exact round.trans ((Nat.le_max_right init _).trans (monotone qs (f init p)))
    · exact ih rest (f init q)

theorem sound {c : Closure} {digest : DigestFn} {ops : List Op} {es : List SyscallEffect}
    {s out : State} {keep : Nat → Prop} (core : Silmaril.X86.State)
    (valid : c.Valid) (run : Run digest ops es s out) (cert : TraceCertificate c es keep) :
    StoreldLoaded c ⟨core, out.mem⟩ ∧ ∀ a, keep a → SameMemoryAt s.mem out.mem a := by
  have bytes := run_bytes run cert.linear
  have permits := run_permissions run cert.linear
  refine ⟨⟨valid, ⟨?_, ?_, ?_⟩, ?_⟩, fun a ha => run_frame run a (fun e he => cert.frame e he a ha)⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      have bound := valid.bounded i
      have upper : p.vaddr + p.memsz ≤ (c.node i).image.maxEnd := by
        unfold Image.maxEnd
        exact maxEnd_member hp
      omega
    · intro p hp v lo hi
      rw [permits, permits, permits]
      exact ⟨(cert.image.permissions i p hp v lo hi _).1,
        (cert.image.permissions i p hp v lo hi _).2.1,
        (cert.image.permissions i p hp v lo hi _).2.2⟩
    · intro p hp flags v lo hi
      rw [bytes]
      exact cert.image.code i p hp flags v lo hi _
    · intro p hp flags v lo hi relro slots
      rw [bytes]
      exact cert.image.data i p hp v lo hi (.inl ⟨flags, relro, slots⟩) _
  · intro i slot j resolves
    obtain ⟨bound, slots⟩ := cert.image.slots i slot j resolves
    show out.mem.readWith .read (c.slotAddress i slot).toNat 8 = _
    rw [← Silmaril.X86.Ext.length_leBytes (c.node j).base 8]
    apply Memory.readWith_eq
    · rw [Memory.Permitted, Memory.checkSpan_iff, Silmaril.X86.Ext.length_leBytes]
      exact ⟨by omega, bound, fun k hk => (permits .read _).trans ((slots k hk).2.1 _).1⟩
    · intro k hk
      have small : k < 8 := by simpa using hk
      rw [bytes, (slots k small).2.2 _, List.getElem?_eq_getElem hk]
  · intro i slot j resolves k hk
    have h := (cert.image.slots i slot j resolves).2 k hk
    exact ⟨h.1, (permits .write _).trans (h.2.1 _).2⟩
  · intro i p hp v lo hi writable
    rw [bytes]
    exact cert.image.data i p hp v lo hi (.inr writable) _

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
