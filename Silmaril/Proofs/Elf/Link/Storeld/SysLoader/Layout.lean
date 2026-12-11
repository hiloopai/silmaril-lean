module

public import Silmaril.Elf.Link.Storeld.SysLoader.Defs
import Mathlib.Data.List.Pairwise

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Process.LPS

theorem pageDown_le (n : Nat) : pageDown n ≤ n := by
  unfold pageDown Silmaril.Elf.Link.Storeld.pageSize
  omega

theorem le_pageUp (n : Nat) : n ≤ pageUp n := by
  unfold pageUp pageDown Silmaril.Elf.Link.Storeld.pageSize
  omega

theorem pageUp_mono {m n : Nat} (h : m ≤ n) : pageUp m ≤ pageUp n := by
  unfold pageUp pageDown Silmaril.Elf.Link.Storeld.pageSize
  omega

theorem pageDown_aligned (n : Nat) : pageDown n % 4096 = 0 := by
  unfold pageDown Silmaril.Elf.Link.Storeld.pageSize
  omega

theorem pageUp_aligned (n : Nat) : pageUp n % 4096 = 0 := pageDown_aligned _

theorem pageUp_eq_of_aligned {n : Nat} (h : n % 4096 = 0) : pageUp n = n := by
  unfold pageUp pageDown Silmaril.Elf.Link.Storeld.pageSize
  omega

theorem maxEnd_le_iff (loads : List Phdr) (init bound : Nat) :
    loads.foldl (fun acc p => max acc (pageUp (p.vaddr + p.memsz))) init ≤ bound ↔
      init ≤ bound ∧ ∀ p ∈ loads, pageUp (p.vaddr + p.memsz) ≤ bound := by
  induction loads generalizing init with
  | nil => simp
  | cons p loads ih => simp only [List.foldl_cons, ih, Nat.max_le, List.forall_mem_cons, and_assoc]

theorem load_end {im : Silmaril.Elf.Link.Storeld.Image} {p : Phdr} (h : p ∈ im.loads) :
    pageUp (p.vaddr + p.memsz) ≤ im.maxEnd := by
  exact ((maxEnd_le_iff _ _ _).mp (Nat.le_refl im.maxEnd)).2 p h

theorem maxEnd_aligned (im : Silmaril.Elf.Link.Storeld.Image) : im.maxEnd % 4096 = 0 := by
  unfold Silmaril.Elf.Link.Storeld.Image.maxEnd
  have fold (ps : List Phdr) (n : Nat) (h : n % 4096 = 0) :
      ps.foldl (fun acc p => max acc (pageUp (p.vaddr + p.memsz))) n % 4096 = 0 := by
    induction ps generalizing n with
    | nil => exact h
    | cons p ps ih =>
      rw [List.foldl_cons]
      apply ih
      rcases Nat.le_total n (pageUp (p.vaddr + p.memsz)) with hp | hp
      · rw [Nat.max_eq_right hp, pageUp_aligned]
      · rw [Nat.max_eq_left hp, h]
  exact fold _ _ rfl

theorem word_nat {n : Nat} (h : n < 2 ^ 64) : (word n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem offset_nat {base : Word} {v : Nat} (h : base.toNat + v < 2 ^ 64) :
    (atOffset base v).toNat = base.toNat + v := by
  simp only [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem round_nat (n : Word) : pageRoundUp (uns n) = (pageUp n.toNat : Int) := by
  simp only [pageRoundUp, uns, pageUp, pageDown, Silmaril.Process.LPS.pageSize,
    Silmaril.Elf.Link.Storeld.pageSize]
  omega

theorem zw_nat {n : Nat} (h : n < 2 ^ 64) : (zw (n : Int)).toNat = n := by
  change (BitVec.ofInt 64 (n : Int)).toNat = n
  rw [BitVec.toNat_ofInt]
  omega

theorem round_word {n : Nat} (bound : pageUp n < 2 ^ 64) :
    (zw (pageRoundUp (uns (word n)))).toNat = pageUp n := by
  rw [round_nat, word_nat ((le_pageUp n).trans_lt bound), zw_nat bound]

theorem round_aligned {n : Nat} (bound : n < 2 ^ 64) (aligned : n % 4096 = 0) :
    zw (pageRoundUp (uns (word n))) = word n := by
  rw [round_nat, word_nat bound, pageUp_eq_of_aligned aligned]
  apply BitVec.eq_of_toNat_eq
  rw [zw_nat bound, word_nat bound]

theorem span_of_load {c : Closure} {i : c.Index} {p : Phdr} {v : Nat}
    (hp : p ∈ (c.node i).image.loads) (_lo : p.vaddr ≤ v) (hi : v < p.vaddr + p.memsz) :
    c.InSpan i ((c.node i).base.toNat + v) := by
  have := (le_pageUp _).trans (load_end hp)
  exact ⟨Nat.le_add_right _ _, by omega⟩

theorem span_outside {c : Closure} (valid : c.Valid) {i j : c.Index} (hne : i ≠ j) {a : Nat}
    (h : c.InSpan i a) :
    a < (c.node j).base.toNat ∨ (c.node j).base.toNat + (c.node j).image.maxEnd ≤ a := by
  have hd := valid.disjoint i j hne
  unfold apart at hd
  unfold Closure.InSpan at h
  omega

theorem load_word_outside {im : Silmaril.Elf.Link.Storeld.Image} {p q : Phdr} (pairwise : im.loads.Pairwise loadPagesApart)
    (hp : p ∈ im.loads) (hq : q ∈ im.loads) (hne : p ≠ q) :
    loadPagesApart p q := by
  let : Std.Symm loadPagesApart := ⟨fun _ _ h => h.symm⟩
  exact pairwise.forall hp hq hne

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
