module

public import Silmaril.Machine.BPF.ISA.Defs
import Silmaril.Proofs.Machine.BPF.ISA.Wire
import Silmaril.Proofs.Machine.BPF.ISA.Classic
import Silmaril.Proofs.Machine.BPF.ISA.Extended

public section
namespace Silmaril.Proofs.Machine.BPF.ISA
open Silmaril.Machine.BPF.ISA

namespace Classic
open Silmaril.Machine.BPF.ISA.Classic

private theorem slots_iff (e : Endian) (ss : List Slot) (is : List Insn) :
    ss.mapM (fun s => decode (Raw.unpack e s)) = some is ↔
      is.map (fun i => (encode i).pack e) = ss := by
  have slot (s : Slot) (i : Insn) : decode (Raw.unpack e s) = some i ↔ (encode i).pack e = s := by
    rw [decode_iff]
    constructor
    · intro h; rw [h, classic_pack_unpack]
    · intro h; rw [← h, classic_unpack_pack]
  induction ss generalizing is with
  | nil => cases is <;> simp
  | cons s ss ih =>
    cases is <;> simp [List.mapM_cons, Option.bind_eq_some_iff, slot, ih]

theorem bytes_iff (e : Endian) (bs : List Byte) (is : List Insn) :
    fromBytes e bs = some is ↔ toBytes e is = bs := by
  simp only [fromBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, slots_iff, toBytes]
  constructor
  · rintro ⟨ss, h, rfl⟩
    exact write_read bs h
  · rintro rfl
    exact ⟨_, read_write _, rfl⟩

end Classic

namespace Extended
open Silmaril.Machine.BPF.ISA.Extended

theorem encode_length (i : Concrete) : (encode i).length = i.slots := by
  cases i with
  | core c =>
    cases c with
    | store _ _ _ s => cases s <;> rfl
    | _ => rfl
  | _ => rfl

private theorem shape (i : Concrete) :
    (∃ r, encode i = [r] ∧ r.code ≠ 0x18) ∨
    (∃ r s, encode i = [r, s] ∧ r.code = 0x18) := by
  have single (r : Raw) (h : encode i = [r]) : r.code ≠ 0x18 := by
    intro bad
    have hc := candidate_encode i
    rw [h] at hc
    simp [Dispatch.candidate, Dispatch.memory, bad] at hc
  cases i with
  | core c =>
    cases c with
    | wide => exact .inr ⟨_, _, rfl, rfl⟩
    | store _ _ _ s => cases s <;> exact .inl ⟨_, rfl, single _ rfl⟩
    | _ => exact .inl ⟨_, rfl, single _ rfl⟩
  | _ => exact .inl ⟨_, rfl, single _ rfl⟩

private theorem program_inverse (p : Profile) (f : Features) (is : List Concrete)
    (ok : is.all (wellFormed p f)) : decodeProgram p f (encodeProgram is) = some is := by
  induction is with
  | nil => simp [encodeProgram, decodeProgram]
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have step := (decode_iff p f (encode i) i).mpr ⟨ok.1, rfl⟩
    change decodeProgram p f (encode i ++ encodeProgram is) = _
    specialize ih ok.2
    generalize encodeProgram is = rs at ih ⊢
    rcases shape i with ⟨r, h, tag⟩ | ⟨r, s, h, tag⟩ <;>
      rw [h] at step ⊢ <;>
      cases rs <;>
      simp only [List.cons_append, List.nil_append, decodeProgram.eq_2, decodeProgram.eq_3,
        tag, ↓reduceIte, step, ih] <;> rfl

theorem program_iff (p : Profile) (f : Features) (rs : List Raw) (is : List Concrete) :
    decodeProgram p f rs = some is ↔ is.all (wellFormed p f) ∧ encodeProgram is = rs := by
  constructor
  · intro h
    fun_induction decodeProgram p f rs generalizing is with
    | case1 => cases h; exact ⟨rfl, rfl⟩
    | case2 => cases h
    | case3 _ _ _ _ ih | case4 _ _ _ ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨i, hi, tail, ht, rfl⟩ := h
      obtain ⟨ok, enc⟩ := (decode_iff ..).mp hi
      obtain ⟨oks, encs⟩ := ih _ ht
      exact ⟨by simp [ok, oks], by change encode i ++ encodeProgram tail = _; rw [enc, encs]; rfl⟩
  · rintro ⟨ok, rfl⟩
    exact program_inverse p f is ok

theorem bytes_iff (e : Endian) (p : Profile) (f : Features) (bs : List Byte) (is : List Concrete) :
    fromBytes e p f bs = some is ↔ is.all (wellFormed p f) ∧ toBytes e is = bs := by
  simp only [fromBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, program_iff, toBytes]
  constructor
  · rintro ⟨ss, h, ok, enc⟩
    refine ⟨ok, ?_⟩
    rw [enc]
    simpa [List.map_map, Function.comp_def, extended_pack_unpack] using write_read bs h
  · rintro ⟨ok, rfl⟩
    refine ⟨_, read_write _, ok, ?_⟩
    simp [List.map_map, Function.comp_def, extended_unpack_pack]

end Extended
end Silmaril.Proofs.Machine.BPF.ISA
