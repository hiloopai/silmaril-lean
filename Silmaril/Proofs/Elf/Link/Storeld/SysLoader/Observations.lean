module

public import Silmaril.Elf.Link.Storeld.SysLoader.Replay
public import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Run
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Sound
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Replay

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process (Access Memory Permissions addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines

/-- Every effect is linear and leaves each selected address untouched. -/
def Framed (keep : Nat → Prop) (es : List SyscallEffect) : Prop :=
  ∀ e ∈ es, LinearEffect e ∧ ∀ a, keep a → MemoryEffectFrame e a

theorem Framed.append {keep : Nat → Prop} {es fs : List SyscallEffect}
    (first : Framed keep es) (rest : Framed keep fs) : Framed keep (es ++ fs) := by
  intro e he
  exact (List.mem_append.mp he).elim (first e) (rest e)

theorem Framed.of_within {keep : Nat → Prop} {e : SyscallEffect} {lo hi : Nat}
    (effect : EffectWithin e lo hi)
    (bound : hi ≤ addressLimit) (outside : ∀ a, keep a → a < lo ∨ hi ≤ a) :
    Framed keep [e] := by
  intro f hf
  simp only [List.mem_singleton] at hf
  subst f
  exact ⟨effect.linear bound, fun a ha => effect.frame bound (outside a ha)⟩

theorem Framed.empty_effect (ret : Word) (keep : Nat → Prop) : Framed keep [mkEffect ret [] []] :=
  .of_within (within_empty ret 0 0) (Nat.zero_le _) (fun a _ => .inr (Nat.zero_le a))

theorem Framed.same {digest : DigestFn} {ops : List Op} {es : List SyscallEffect} {s out : State}
    {keep : Nat → Prop} (h : Framed keep es) (run : Run digest ops es s out) {a : Nat} (ha : keep a) :
    SameMemoryAt s.mem out.mem a := run_frame run a (fun e he => (h e he).2 a ha)

theorem overwriteAt_inside {α : Type} {b n a : Nat} (h₁ : b ≤ a) (h₂ : a < b + n)
    (v old : α) : overwriteAt b n a v old = v := by
  simp [overwriteAt, inside, h₁, h₂]

theorem overwriteAt_outside {α : Type} {b n a : Nat} (h : a < b ∨ b + n ≤ a)
    (v old : α) : overwriteAt b n a v old = old := by
  have ho : ¬ (b ≤ a ∧ a < b + n) := by omega
  simp [overwriteAt, inside, ho]

theorem mapped_byte {mem : Memory} {a n prot : Word} {bs : List Byte} {k : Nat}
    (length : bs.length ≤ n.toNat) (bound : a.toNat + n.toNat ≤ addressLimit) (hk : k < n.toNat) :
    (applyMemoryEffect mem (loaderMapEffect a n prot bs)).bytes.get? (a.toNat + k) =
      some (bs[k]?.getD 0) := by
  rw [effect_bytes _ _ _ ((within_map _ _ _ _ length).linear bound)]
  have hitZero : ∀ prior : Option Byte, overwriteAt a.toNat n.toNat (a.toNat + k) (some 0) prior =
      some 0 := fun _ => overwriteAt_inside (by omega) (by omega) _ _
  cases bs with
  | nil => exact hitZero _
  | cons b bs =>
    simp only [byteEffect, loaderMapEffect, List.foldl_nil, List.foldl_cons, List.isEmpty_cons,
      Bool.false_eq_true, ite_false, hitZero, Nat.add_sub_cancel_left]
    by_cases h : k < (b :: bs).length
    · rw [overwriteAt_inside (by omega) (by omega), List.getElem?_eq_getElem h]
      rfl
    · rw [overwriteAt_outside (by omega), List.getElem?_eq_none (by omega)]
      rfl

theorem mapped_permissions {mem : Memory} {a n prot : Word} {bs : List Byte} {k : Nat}
    (length : bs.length ≤ n.toNat) (bound : a.toNat + n.toNat ≤ addressLimit) (hk : k < n.toNat)
    (access : Access) :
    (applyMemoryEffect mem (loaderMapEffect a n prot bs)).permits access (a.toNat + k) =
      (⟨(loaderProt a n prot).read, (loaderProt a n prot).write,
        (loaderProt a n prot).exec⟩ : Permissions).allows access := by
  rw [effect_permissions _ _ _ _ ((within_map _ _ _ _ length).linear bound)]
  simp only [permissionsEffect, loaderMapEffect, List.foldl_nil, List.foldl_cons, loaderProt]
  exact overwriteAt_inside (by omega) (by omega) _ _

theorem zeroed_byte {mem : Memory} {a n : Word} {k : Nat}
    (bound : a.toNat + n.toNat ≤ addressLimit) (hk : k < n.toNat) :
    (applyMemoryEffect mem (mkEffect a [] [(a, n)])).bytes.get? (a.toNat + k) = some 0 := by
  rw [effect_bytes _ _ _ ((within_zero _ _).linear bound)]
  change overwriteAt a.toNat n.toNat (a.toNat + k) (some 0) _ = _
  exact overwriteAt_inside (by omega) (by omega) _ _

theorem zeroed_permissions {mem : Memory} {a n : Word} {k : Nat}
    (bound : a.toNat + n.toNat ≤ addressLimit) (hk : k < n.toNat) (access : Access) :
    (applyMemoryEffect mem (mkEffect a [] [(a, n)])).permits access (a.toNat + k) =
      (access != .execute) := by
  rw [effect_permissions _ _ _ _ ((within_zero _ _).linear bound)]
  change overwriteAt a.toNat n.toNat (a.toNat + k) (access != .execute) _ = _
  exact overwriteAt_inside (by omega) (by omega) _ _

theorem protected_permissions {mem : Memory} {a n prot : Word} {k : Nat}
    (bound : a.toNat + n.toNat ≤ addressLimit) (hk : k < n.toNat) (access : Access) :
    (applyMemoryEffect mem (loaderProtectEffect a n prot)).permits access (a.toNat + k) =
      (⟨(loaderProt a n prot).read, (loaderProt a n prot).write,
        (loaderProt a n prot).exec⟩ : Permissions).allows access := by
  rw [effect_permissions _ _ _ _ ((within_protect _ _ _).linear bound)]
  change overwriteAt a.toNat n.toNat (a.toNat + k) _ _ = _
  exact overwriteAt_inside (by omega) (by omega) _ _

theorem bytes_length (b : Silmaril.X86.Link.Blob) : b.bytes.toList.length = b.len := by
  simp [Silmaril.X86.Link.Blob.bytes, Silmaril.X86.Link.Blob.bytesOf]

theorem blob_get (b : Silmaril.X86.Link.Blob) {k : Nat} (hk : k < b.len) :
    b.bytes.toList[k]? = some (Silmaril.X86.Link.Blob.byteAt b.n k) := by
  simp [Silmaril.X86.Link.Blob.bytes, Silmaril.X86.Link.Blob.bytesOf, hk]

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
