module

public import Silmaril.Machine.BPF.Core.Layouts
import Silmaril.Proofs.Machine.BPF.Core.Relocation

/-! # CO-RE agreement, preservation and relocation between changed layouts -/

public section
namespace Silmaril.Machine.BPF.Core

/-- A successful bitfield read is aligned and contains the entire bit range. -/
theorem bitWindow_covers (offset bits base : Nat) (w : Window)
    (h : bitWindow offset bits base = .ok w) :
    w.bitSize = bits ∧ w.byteSize ∈ [1, 2, 4, 8] ∧ base ≤ w.byteSize ∧
      w.byteOff % w.byteSize = 0 ∧ 8 * w.byteOff ≤ offset ∧
      offset + bits ≤ 8 * (w.byteOff + w.byteSize) :=
  Proofs.Machine.BPF.Core.bitWindow_covers offset bits base w h

/-- A miss leaves the candidate pool intact. The query kind determines poisoning. -/
theorem select_missing (pool : List Nat) (original : Value) (poisonMissing : Bool) :
    select pool original poisonMissing [] =
      .ok ⟨⟨original, { val := 0 }, poisonMissing⟩, pool⟩ := rfl

/-- Both slots of a wide constant receive the marker on a missing-value poison. -/
theorem poison_wide (d : Decision) (s t : Slot) (wide : s.code = 0x18)
    (missing : d.poison = true) :
    patch d s (some t) = .ok ⟨poisoned, some poisoned⟩ := by
  simp [patch, wide, missing]

/-- Successful selection keeps every hit, all agreeing on offset and value. -/
theorem select_agrees (pool : List Nat) (original : Value) (poisonMissing : Bool)
    (first : Hit) (rest : List Hit) (out : Resolution)
    (h : select pool original poisonMissing (first :: rest) = .ok out) :
    out.decision = ⟨original, first.value, false⟩ ∧
    out.candidates = (first :: rest).map Hit.id ∧
    ∀ x ∈ rest, x.bitOffset = first.bitOffset ∧ x.value.val = first.value.val :=
  Proofs.Machine.BPF.Core.select_agrees pool original poisonMissing first rest out h

/-- An accepted safe memory edit writes the exact offset and preserves operands. -/
theorem patchMem_exact (d : Decision) (s : Slot) (e : Edit)
    (safe : d.unsafeResize = false) (h : patchMem d s = .ok e) :
    e.first.off.toNat = d.target.val ∧ d.target.val ≤ 32767 ∧
      e.first.dst = s.dst ∧ e.first.src = s.src ∧ e.first.imm = s.imm ∧
      e.second = none :=
  Proofs.Machine.BPF.Core.patchMem_exact d s e safe h

/-- A literal edit reconstructs any u64 exactly and preserves both slot headers. -/
theorem patchWide_exact (d : Decision) (s t : Slot) (e : Edit)
    (fit : d.target.val < 2^64) (h : patchWide d s t = .ok e) :
    ∃ hi, e.second = some hi ∧ hi.imm.toNat * 2^32 + e.first.imm.toNat = d.target.val ∧
      e.first = { s with imm := e.first.imm } ∧ hi = { t with imm := hi.imm } :=
  Proofs.Machine.BPF.Core.patchWide_exact d s t e fit h

/-- A successful patch preserves length and slots outside its two-slot envelope. -/
theorem patchAt_preserves (d : Decision) (code out : List Slot) (off : Nat)
    (h : patchAt d code off = .ok out) :
    out.length = code.length ∧
    ∀ j, off / 8 ≠ j → off / 8 + 1 ≠ j → out[j]? = code[j]? :=
  Proofs.Machine.BPF.Core.patchAt_preserves d code out off h

/-- Single-record preservation includes poison and width changes. -/
theorem relocate_preserves (src dst : BTF.Graph) (p : Profile) (st out : State)
    (r : BTF.CoreRelo) (h : relocate src dst p st r = .ok out) :
    out.code.length = st.code.length ∧
    ∀ j, r.insnOff / 8 ≠ j → r.insnOff / 8 + 1 ≠ j → out.code[j]? = st.code[j]? :=
  Proofs.Machine.BPF.Core.relocate_preserves src dst p st out r h

/-- Frame and length preservation compose over the stateful relocation fold. -/
theorem records_preserve (src dst : BTF.Graph) (p : Profile) (st out : State)
    (rs : List BTF.CoreRelo) (h : rs.foldlM (relocate src dst p) st = .ok out) :
    out.code.length = st.code.length ∧
    ∀ j, (∀ r ∈ rs, r.insnOff / 8 ≠ j ∧ r.insnOff / 8 + 1 ≠ j) →
      out.code[j]? = st.code[j]? :=
  Proofs.Machine.BPF.Core.records_preserve src dst p st out rs h

/-- The frame depends only on the selected section’s records. -/
theorem section_preserves (src dst : BTF.Graph) (p : Profile) (ext : BTF.Ext)
    (name : Symbol) (code : List Slot) (out : State)
    (h : relocateSection src dst p ext name code = .ok out) :
    ∃ rs, sectionRecords src ext name = .ok rs ∧ out.code.length = code.length ∧
      ∀ j, (∀ r ∈ rs, r.insnOff / 8 ≠ j ∧ r.insnOff / 8 + 1 ≠ j) →
        out.code[j]? = code[j]? :=
  Proofs.Machine.BPF.Core.section_preserves src dst p ext name code out h

open Layouts

/-- Moving x to member 1 at byte n and widening u32 to u64 relocates an LDXW
to LDXDW. The section metadata still specifies local member 0. -/
theorem moved_load (n : Nat) (h : n ≤ 32767) (dst base : ISA.Reg) (tail : List Slot) :
    relocateSection source (destination n 8) {} metadata [112] (load dst base :: tail) =
      .ok ⟨⟨0x79, dst, base, BitVec.ofNat 16 n, 0⟩ :: tail, [(2, [3])]⟩ :=
  Proofs.Machine.BPF.Core.moved_load n h dst base tail

end Silmaril.Machine.BPF.Core
