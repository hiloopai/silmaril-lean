module

public import Silmaril.Elf.Link.Storeld.SysLoader.Replay

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process.LPS

private def Replacement {α : Type} (f : α → α) : Prop :=
  (∀ x, f x = x) ∨ ∃ y, ∀ x, f x = y

private theorem overwrite_replacement {α : Type} (a n addr : Nat) (x : α) :
    Replacement (overwriteAt a n addr x) := by
  by_cases h : inside a n addr = true
  · exact .inr ⟨x, fun _ => by simp [overwriteAt, h]⟩
  · exact .inl fun _ => by simp [overwriteAt, h]

private theorem fold_replacement {α β : Type} (f : α → β → α)
    (h : ∀ y, Replacement (f · y)) (xs : List β) (g : α → α) (hg : Replacement g) :
    Replacement (fun x => xs.foldl f (g x)) := by
  induction xs generalizing g with
  | nil => exact hg
  | cons y ys ih =>
    refine ih (fun x => f (g x) y) ?_
    rcases h y with identity | ⟨k, const⟩
    · rcases hg with same | ⟨v, known⟩
      · exact .inl fun x => (identity (g x)).trans (same x)
      · exact .inr ⟨v, fun x => (identity (g x)).trans (known x)⟩
    · exact .inr ⟨k, fun x => const (g x)⟩

private theorem byteEffect_replacement (e : SyscallEffect) (addr : Nat) :
    Replacement (byteEffect e addr) := by
  refine fold_replacement _ (fun (w : Word × List Byte) => overwrite_replacement w.1.toNat w.2.length addr _) _ _ ?_
  refine fold_replacement _ (fun (z : Word × Word) => overwrite_replacement z.1.toNat z.2.toNat addr _) _ _ ?_
  exact fold_replacement _ (fun (u : Word × Word) => overwrite_replacement u.1.toNat u.2.toNat addr _) _ id
    (.inl fun _ => rfl)

private theorem bytesAt_known {trace : List SyscallEffect} {addr : Nat} {b : Byte}
    (h : bytesAt trace addr none = some b) (prior : Option Byte) :
    bytesAt trace addr prior = some b := by
  have shape : Replacement (bytesAt trace addr) :=
    fold_replacement _ (fun e => byteEffect_replacement e addr) _ id (.inl fun _ => rfl)
  rcases shape with identity | ⟨_, known⟩
  · rw [identity] at h
    contradiction
  · exact (known prior).trans ((known none).symm.trans h)

theorem checkImageEffects_sound {c : Closure} {trace : List SyscallEffect}
    (checked : checkImageEffects c trace = true) : ImageEffects c trace := by
  simp only [checkImageEffects, List.all_eq_true, Bool.and_eq_true] at checked
  have loads (i : c.Index) (p : Silmaril.Elf.Link.DynElf.Elf.Phdr) (hp : p ∈ (c.node i).image.loads)
      (v : Nat) (lo : p.vaddr ≤ v) (hi : v < p.vaddr + p.memsz) := by
    have h := (checked i (List.mem_finRange i)).1 p hp (v - p.vaddr) (List.mem_range.mpr (by omega))
    rwa [show p.vaddr + (v - p.vaddr) = v by omega] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i p hp v lo hi prior
    have h := (loads i p hp v lo hi).1.1 prior (by cases prior <;> simp)
    simpa only [beq_iff_eq, and_assoc] using h
  · intro i p hp flags v lo hi prior
    have h := (loads i p hp v lo hi).1.2
    simp only [flags, beq_self_eq_true, ite_true, beq_iff_eq] at h
    exact bytesAt_known h prior
  · intro i p hp v lo hi data prior
    have h := (loads i p hp v lo hi).2
    have guard :
        ((p.flags == 6) && (c.node i).image.inRelro v &&
            !inside ((c.node i).image.slotAddr 0) (8 * (c.node i).image.header.nrefs) v ||
          (c.node i).image.writable p v) = true := by
      rcases data with ⟨flags, relro, slots⟩ | writable
      · simp [flags, relro, inside, Image.inSlots] at slots ⊢
        omega
      · simp [writable]
    simp only [guard, ite_true] at h
    exact bytesAt_known (beq_iff_eq.mp h) prior
  · intro i slot j resolved
    have inRange : slot < (c.node i).targets.length := by
      by_contra h
      have blank : (c.node i).targets[slot]? = none := List.getElem?_eq_none (by omega)
      simp [Closure.resolve, blank] at resolved
    have checks := (checked i (List.mem_finRange i)).2 slot (List.mem_range.mpr inRange)
    rw [resolved] at checks
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checks
    refine ⟨checks.1, fun k hk => ?_⟩
    have h := checks.2 k (List.mem_range.mpr hk)
    refine ⟨by simpa [inside, Closure.InSpan] using h.1.1, ?_, ?_⟩
    · intro prior
      have hp := h.1.2 prior (by cases prior <;> simp)
      simpa using hp
    · intro prior
      cases he : (Silmaril.X86.Ext.leBytes (c.node j).base 8)[k]? with
      | none => simp [he] at h
      | some b =>
        have value : bytesAt trace ((c.slotAddress i slot).toNat + k) none = some b :=
          beq_iff_eq.mp (by simpa only [he] using h.2.2)
        simpa only [he] using bytesAt_known value prior

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
