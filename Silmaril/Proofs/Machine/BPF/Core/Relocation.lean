module

public import Silmaril.Machine.BPF.Core.Layouts
import all Init.Data.List.Control
import all Init.Data.List.SplitOn.Basic

/-! Proofs for successful resolution and instruction preservation. -/

public section
namespace Silmaril.Proofs.Machine.BPF.Core
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Core

theorem bitWindow_covers (offset bits base : Nat) (w : Window)
    (h : bitWindow offset bits base = .ok w) :
    w.bitSize = bits ∧ w.byteSize ∈ [1, 2, 4, 8] ∧ base ≤ w.byteSize ∧
      w.byteOff % w.byteSize = 0 ∧ 8 * w.byteOff ≤ offset ∧
      offset + bits ≤ 8 * (w.byteOff + w.byteSize) := by
  unfold bitWindow at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · contradiction
  next sz found =>
    have mem := List.mem_of_find?_eq_some found
    have cover := List.find?_some found
    simp only [decide_eq_true_eq] at cover
    cases h
    refine ⟨rfl, mem, cover.1, Nat.mul_mod_left _ _, ?_, cover.2⟩
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _

theorem write_frame (e : Edit) (code : List Slot) (i j : Nat)
    (h : i ≠ j) (h' : i + 1 ≠ j) :
    (e.write code i)[j]? = code[j]? := by
  unfold Edit.write
  cases e.second <;> simp only [List.getElem?_set_ne h, List.getElem?_set_ne h']

theorem patchAt_preserves (d : Decision) (code out : List Slot) (off : Nat)
    (h : patchAt d code off = .ok out) :
    out.length = code.length ∧
    ∀ j, off / 8 ≠ j → off / 8 + 1 ≠ j → out[j]? = code[j]? := by
  unfold patchAt at h
  cases he : editAt d code off with
  | error _ => simp [he, Except.map] at h
  | ok e =>
    rw [he] at h
    have ho := Except.ok.inj h
    subst out
    constructor
    · unfold Edit.write
      cases hs : e.second <;> simp [hs]
    · exact write_frame e code _

theorem relocate_preserves (src dst : BTF.Graph) (p : Profile) (st out : State)
    (r : BTF.CoreRelo) (h : relocate src dst p st r = .ok out) :
    out.code.length = st.code.length ∧
    ∀ j, r.insnOff / 8 ≠ j → r.insnOff / 8 + 1 ≠ j → out.code[j]? = st.code[j]? := by
  unfold relocate at h
  cases hr : resolve src dst p r (st.cache.lookup r.typeId) with
  | error _ => simp [hr] at h
  | ok res =>
    simp only [hr] at h
    cases he : patchAt res.decision st.code r.insnOff with
    | error _ => simp [he, Except.map] at h
    | ok code =>
      rw [he] at h
      have ho := Except.ok.inj h
      subst out
      exact patchAt_preserves _ _ _ _ he

theorem records_preserve (src dst : BTF.Graph) (p : Profile) (st out : State)
    (rs : List BTF.CoreRelo) (h : rs.foldlM (relocate src dst p) st = .ok out) :
    out.code.length = st.code.length ∧
    ∀ j, (∀ r ∈ rs, r.insnOff / 8 ≠ j ∧ r.insnOff / 8 + 1 ≠ j) →
      out.code[j]? = st.code[j]? := by
  induction rs generalizing st with
  | nil =>
    have ho := Except.ok.inj h
    subst out
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons r rs ih =>
    rw [List.foldlM_cons] at h
    cases hr : relocate src dst p st r with
    | error _ => rw [hr] at h; contradiction
    | ok mid =>
      rw [hr] at h
      obtain ⟨l, f⟩ := relocate_preserves _ _ _ _ _ _ hr
      obtain ⟨l', f'⟩ := ih mid h
      refine ⟨l'.trans l, fun j hj => ?_⟩
      obtain ⟨a, b⟩ := hj r (by simp)
      exact (f' j (fun s hs => hj s (List.mem_cons_of_mem r hs))).trans (f j a b)

theorem section_preserves (src dst : BTF.Graph) (p : Profile) (ext : BTF.Ext)
    (name : Symbol) (code : List Slot) (out : State)
    (h : relocateSection src dst p ext name code = .ok out) :
    ∃ rs, sectionRecords src ext name = .ok rs ∧ out.code.length = code.length ∧
      ∀ j, (∀ r ∈ rs, r.insnOff / 8 ≠ j ∧ r.insnOff / 8 + 1 ≠ j) →
        out.code[j]? = code[j]? := by
  unfold relocateSection at h
  cases hr : sectionRecords src ext name with
  | error _ => rw [hr] at h; contradiction
  | ok rs =>
    rw [hr] at h
    exact ⟨rs, rfl, records_preserve src dst p { code } out rs h⟩

private theorem agreement (first : Hit) (rest : List Hit)
    (h : rest.forM (agree first) = .ok ()) :
    ∀ x ∈ rest, x.bitOffset = first.bitOffset ∧ x.value.val = first.value.val := by
  induction rest with
  | nil => simp
  | cons a rest ih =>
    change (agree first a >>= fun _ => rest.forM (agree first)) = .ok () at h
    unfold agree at h
    split at h
    · contradiction
    split at h
    · contradiction
    intro x hx
    cases hx with
    | head => grind
    | tail _ hx => exact ih h _ hx

theorem select_agrees (pool : List Nat) (original : Value) (poisonMissing : Bool)
    (first : Hit) (rest : List Hit) (out : Resolution)
    (h : select pool original poisonMissing (first :: rest) = .ok out) :
    out.decision = ⟨original, first.value, false⟩ ∧
    out.candidates = (first :: rest).map Hit.id ∧
    ∀ x ∈ rest, x.bitOffset = first.bitOffset ∧ x.value.val = first.value.val := by
  simp only [select] at h
  cases ha : rest.forM (agree first) with
  | error _ => rw [ha] at h; contradiction
  | ok u =>
    rw [ha] at h
    have ho := Except.ok.inj h
    subst out
    exact ⟨rfl, rfl, agreement first rest ha⟩

theorem patchMem_exact (d : Decision) (s : Slot) (e : Edit)
    (safe : d.unsafeResize = false) (h : patchMem d s = .ok e) :
    e.first.off.toNat = d.target.val ∧ d.target.val ≤ 32767 ∧
      e.first.dst = s.dst ∧ e.first.src = s.src ∧ e.first.imm = s.imm ∧
      e.second = none := by
  unfold patchMem at h
  split at h
  · contradiction
  split at h
  · contradiction
  simp only [safe, Bool.false_eq_true, ↓reduceIte] at h
  have hv : (BitVec.ofNat 16 d.target.val).toNat = d.target.val := by
    rw [BitVec.toNat_ofNat]
    omega
  split at h
  · cases h
    exact ⟨hv, by omega, rfl, rfl, rfl, rfl⟩
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact ⟨hv, by omega, rfl, rfl, rfl, rfl⟩

theorem patchWide_exact (d : Decision) (s t : Slot) (e : Edit)
    (fit : d.target.val < 2^64) (h : patchWide d s t = .ok e) :
    ∃ hi, e.second = some hi ∧ hi.imm.toNat * 2^32 + e.first.imm.toNat = d.target.val ∧
      e.first = { s with imm := e.first.imm } ∧ hi = { t with imm := hi.imm } := by
  unfold patchWide at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  simp only [BitVec.toNat_ofNat]
  omega

open Layouts

-- Evaluate the graph search while retaining symbolic layout arithmetic.
set_option maxRecDepth 4096
attribute [local cbv_opaque] Nat.add Nat.mul Nat.div
theorem moved_load (n : Nat) (h : n ≤ 32767) (dst base : ISA.Reg) (tail : List Slot) :
    relocateSection source (destination n 8) {} metadata [112] (load dst base :: tail) =
      .ok ⟨⟨0x79, dst, base, BitVec.ofNat 16 n, 0⟩ :: tail, [(2, [3])]⟩ := by
  cbv
  simp (disch := omega) only [Nat.add_eq, Nat.mul_eq, ite_eq_right, Nat.zero_mul]
  cbv
  simp (disch := omega) only [Nat.add_eq, Nat.mul_eq, Nat.zero_add, ite_eq_right]
  cbv
  have he : (n.mul 8).div 8 = n := by change n * 8 / 8 = n; omega
  simp (disch := omega) only [he, ite_eq_right]
  cbv
end Silmaril.Proofs.Machine.BPF.Core
