module

public import Silmaril.Elf.Link.Storeld.SysLoader.Replay
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Sound

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process (addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines

theorem run_append {digest : DigestFn} {xs ys : List Op} {es fs : List SyscallEffect}
    {s mid out : State} (first : Run digest xs es s mid) (rest : Run digest ys fs mid out) :
    Run digest (xs ++ ys) (es ++ fs) s out := by
  induction first with
  | nil => exact rest
  | cons step _ ih => exact .cons step (ih rest)

theorem run_split {digest : DigestFn} (xs : List Op) {ys : List Op} {es : List SyscallEffect}
    {s out : State} (run : Run digest (xs ++ ys) es s out) :
    ∃ es₁ es₂ mid, es = es₁ ++ es₂ ∧ Run digest xs es₁ s mid ∧ Run digest ys es₂ mid out := by
  induction xs generalizing s es with
  | nil => exact ⟨[], es, s, rfl, .nil s, run⟩
  | cons x xs ih =>
    cases run with
    | cons step rest =>
      obtain ⟨es₁, es₂, mid, rfl, first, last⟩ := ih rest
      exact ⟨_ :: es₁, es₂, mid, rfl, .cons step first, last⟩

theorem run_one {digest : DigestFn} {op : Op} {es : List SyscallEffect}
    {s out : State} (run : Run digest [op] es s out) :
    ∃ e, es = [e] ∧ Step digest op s e out := by
  cases run with
  | cons step tail =>
    cases tail
    exact ⟨_, rfl, step⟩

theorem syscall_step {digest : DigestFn} {call : Call} {s out : State} {e : SyscallEffect} {ret : Word}
    (ok : call.spec (call.input s.mem) s.model (.ok e out.model []))
    (mem : out.mem = applyMemoryEffect s.mem e) (result : e.ret = ret)
    (success : ret.toInt ≥ 0) : Step digest (.syscall call ret) s e out := by
  cases out
  cases mem
  exact .syscall ok result success

/-- Each memory operation of an effect lies in the half-open interval `[lo, hi)`. -/
structure EffectWithin (e : SyscallEffect) (lo hi : Nat) : Prop where
  unmaps : ∀ u ∈ e.unmaps, lo ≤ u.1.toNat ∧ u.1.toNat + u.2.toNat ≤ hi
  zeros : ∀ z ∈ e.zeros, lo ≤ z.1.toNat ∧ z.1.toNat + z.2.toNat ≤ hi
  writes : ∀ w ∈ e.writes, lo ≤ w.1.toNat ∧ w.1.toNat + w.2.length ≤ hi
  copies : e.copies = []
  protects : ∀ p ∈ e.protects, lo ≤ p.addr.toNat ∧ p.addr.toNat + p.len.toNat ≤ hi

theorem EffectWithin.linear {e : SyscallEffect} {lo hi : Nat}
    (h : EffectWithin e lo hi) (bound : hi ≤ addressLimit) : LinearEffect e :=
  ⟨fun u hu => (h.unmaps u hu).2.trans bound, fun z hz => (h.zeros z hz).2.trans bound,
    fun w hw => (h.writes w hw).2.trans bound, h.copies⟩

theorem EffectWithin.frame {e : SyscallEffect} {lo hi a : Nat}
    (h : EffectWithin e lo hi) (bound : hi ≤ addressLimit) (outside : a < lo ∨ hi ≤ a) :
    MemoryEffectFrame e a := by
  have region (b n : Nat) (inside : lo ≤ b ∧ b + n ≤ hi) : outsideRange b n a := by
    omega
  have bytes (b n : Nat) (inside : lo ≤ b ∧ b + n ≤ hi) : outsideWrapping b n a := by
    intro k hk
    rw [Nat.mod_eq_of_lt (show b + k < 2 ^ 64 by change hi ≤ 2 ^ 64 at bound; omega)]
    omega
  exact ⟨fun u hu => region _ _ (h.unmaps u hu), fun u hu => bytes _ _ (h.unmaps u hu),
    fun z hz => region _ _ (h.zeros z hz), fun z hz => bytes _ _ (h.zeros z hz),
    by simp [h.copies], fun w hw => bytes _ _ (h.writes w hw), fun p hp => region _ _ (h.protects p hp)⟩

theorem EffectWithin.mono {e : SyscallEffect} {lo hi lo' hi' : Nat}
    (h : EffectWithin e lo hi) (lower : lo' ≤ lo) (upper : hi ≤ hi') : EffectWithin e lo' hi' :=
  ⟨fun u hu => ⟨lower.trans (h.unmaps u hu).1, (h.unmaps u hu).2.trans upper⟩,
    fun z hz => ⟨lower.trans (h.zeros z hz).1, (h.zeros z hz).2.trans upper⟩,
    fun w hw => ⟨lower.trans (h.writes w hw).1, (h.writes w hw).2.trans upper⟩, h.copies,
    fun p hp => ⟨lower.trans (h.protects p hp).1, (h.protects p hp).2.trans upper⟩⟩

theorem within_empty (ret : Word) (lo hi : Nat) :
    EffectWithin (mkEffect ret [] []) lo hi :=
  ⟨by simp [mkEffect], by simp [mkEffect], by simp [mkEffect], rfl, by simp [mkEffect]⟩

theorem within_store (addr : Word) (bs : List Byte) :
    EffectWithin (mkEffect 0 [(addr, bs)] []) addr.toNat (addr.toNat + bs.length) :=
  ⟨by simp [mkEffect], by simp [mkEffect], by simp [mkEffect], rfl, by simp [mkEffect]⟩

theorem within_map (a n prot : Word) (bs : List Byte) (length : bs.length ≤ n.toNat) :
    EffectWithin (loaderMapEffect a n prot bs) a.toNat (a.toNat + n.toNat) := by
  constructor <;> simp [loaderMapEffect, loaderProt]
  exact fun _ => length

theorem within_unmap (ret a n : Word) :
    EffectWithin { ret := ret, writes := [], zeros := [], unmaps := [(a, n)] }
      a.toNat (a.toNat + n.toNat) := by
  constructor <;> simp

theorem within_zero (a n : Word) :
    EffectWithin (mkEffect a [] [(a, n)]) a.toNat (a.toNat + n.toNat) := by
  constructor <;> simp [mkEffect]

theorem within_protect (a n prot : Word) :
    EffectWithin (loaderProtectEffect a n prot) a.toNat (a.toNat + n.toNat) := by
  constructor <;> simp [loaderProtectEffect, loaderProt]

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
