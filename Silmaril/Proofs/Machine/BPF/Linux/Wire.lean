module

public import Silmaril.Machine.BPF.Linux.Wire
import Silmaril.Machine.BPF.ISA.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Linux
open Silmaril.Machine.BPF
open Silmaril.Machine.BPF.Linux
open Silmaril.Machine.BPF.ISA (Byte Endian)
open Silmaril.Machine.BPF.ISA.Extended (Raw Features Profile)

private theorem extra_layout (i : Extra) :
    Extra.candidate i.encode = some i ∧ i.encode.code ≠ 0x18 := by
  cases i with
  | acquire z | release z =>
    cases z <;> simp +decide [Extra.encode, Extra.candidate, ISA.Extended.sizeCode, ISA.Extended.Dispatch.sizeFrom]
  | cast dir => cases dir <;> simp +decide [Extra.encode, Extra.candidate]
  | mayGoto => simp +decide [Extra.encode, Extra.candidate]

theorem base_rejects_extra (p : Profile) (f : Features) (i : Extra) :
    ISA.Extended.decode p f [i.encode] = none := by
  open ISA.Extended.Dispatch in
  cases i with
  | acquire z | release z =>
    cases z <;> simp +decide [ISA.Extended.decode, Extra.encode, ISA.Extended.sizeCode,
      candidate, memory, atomicOf]
  | cast dir => cases dir <;> simp +decide [ISA.Extended.decode, Extra.encode, candidate, alu, sxOf]
  | mayGoto => simp +decide [ISA.Extended.decode, Extra.encode, candidate, jump, condOf]

theorem decode_iff (f : Features) (rs : List Raw) (i : Concrete) :
    decode f rs = some i ↔ wellFormed f i ∧ encode i = rs := by
  constructor
  · unfold decode
    cases h : ISA.Extended.decode .linux618 f rs with
    | some j =>
      intro eq
      cases eq
      exact (ISA.Extended.decode_iff ..).mp h
    | none =>
      match rs with
      | [] | _ :: _ :: _ => simp
      | [r] =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
        rintro ⟨j, _, hj⟩
        split at hj
        · rename_i ok
          cases hj
          exact ⟨ok.1, congrArg (fun x => [x]) ok.2⟩
        · cases hj
  · rintro ⟨ok, rfl⟩
    cases i with
    | base j =>
      have h := (ISA.Extended.decode_iff .linux618 f _ j).mpr ⟨ok, rfl⟩
      simp [decode, encode, h]
    | extra j =>
      change j.wellFormed f at ok
      simp [decode, encode, base_rejects_extra, (extra_layout j).1, ok]

private theorem shape (f : Features) (i : Concrete) (ok : wellFormed f i) :
    (∃ r, encode i = [r] ∧ r.code ≠ 0x18) ∨
    (∃ r s, encode i = [r, s] ∧ r.code = 0x18) := by
  cases i with
  | extra j => exact .inl ⟨_, rfl, (extra_layout j).2⟩
  | base j =>
    have single (r : Raw) (h : ISA.Extended.encode j = [r]) : r.code ≠ 0x18 := by
      intro tag
      have dec := (ISA.Extended.decode_iff .linux618 f [r] j).mpr ⟨ok, h⟩
      simp [ISA.Extended.decode, ISA.Extended.Dispatch.candidate, ISA.Extended.Dispatch.memory, tag] at dec
    cases j with
    | core c =>
      cases c with
      | wide => exact .inr ⟨_, _, rfl, rfl⟩
      | store _ _ _ s => cases s <;> exact .inl ⟨_, rfl, single _ rfl⟩
      | _ => exact .inl ⟨_, rfl, single _ rfl⟩
    | _ => exact .inl ⟨_, rfl, single _ rfl⟩

private theorem program_inverse (f : Features) (p : List Concrete) (ok : p.all (wellFormed f)) :
    decodeProgram f (encodeProgram p) = some p := by
  induction p with
  | nil => simp [encodeProgram, decodeProgram]
  | cons i p ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have head := (decode_iff f (encode i) i).mpr ⟨ok.1, rfl⟩
    change decodeProgram f (encode i ++ encodeProgram p) = _
    specialize ih ok.2
    generalize encodeProgram p = rs at ih ⊢
    rcases shape f i ok.1 with ⟨r, enc, tag⟩ | ⟨r, s, enc, tag⟩ <;>
      rw [enc] at head ⊢ <;> cases rs <;>
      simp only [List.cons_append, List.nil_append, decodeProgram.eq_2, decodeProgram.eq_3,
        tag, ↓reduceIte, head, ih] <;> rfl

theorem decodeProgram_iff (f : Features) (rs : List Raw) (p : List Concrete) :
    decodeProgram f rs = some p ↔ p.all (wellFormed f) ∧ encodeProgram p = rs := by
  constructor
  · intro h
    fun_induction decodeProgram f rs generalizing p with
    | case1 => cases h; exact ⟨rfl, rfl⟩
    | case2 => cases h
    | case3 _ _ _ _ ih | case4 _ _ _ ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨i, hi, tail, ht, rfl⟩ := h
      obtain ⟨ok, enc⟩ := (decode_iff ..).mp hi
      obtain ⟨oks, encs⟩ := ih _ ht
      exact ⟨by simp [ok, oks], by change encode i ++ encodeProgram tail = _; rw [enc, encs]; rfl⟩
  · rintro ⟨ok, rfl⟩
    exact program_inverse f p ok

theorem fromBytes_iff (e : Endian) (f : Features) (bs : List Byte) (p : List Concrete) :
    fromBytes e f bs = some p ↔ p.all (wellFormed f) ∧ toBytes e p = bs := by
  simp only [fromBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, decodeProgram_iff, toBytes]
  constructor
  · rintro ⟨ss, h, ok, enc⟩
    refine ⟨ok, ?_⟩
    rw [enc]
    simpa [List.map_map, Function.comp_def, Raw.pack_unpack] using ISA.Wire.write_read bs h
  · rintro ⟨ok, rfl⟩
    exact ⟨_, ISA.Wire.read_write _, ok, by simp [List.map_map, Function.comp_def, Raw.unpack_pack]⟩

theorem fromBytes_embed (e : Endian) (f : Features) (bs : List Byte) (p : List ISA.Extended.Concrete) :
    fromBytes e f bs = some (embed p) ↔ ISA.Extended.fromBytes e .linux618 f bs = some p := by
  rw [fromBytes_iff, ISA.Extended.fromBytes_iff]
  simp [embed, wellFormed, toBytes, ISA.Extended.toBytes, encodeProgram, ISA.Extended.encodeProgram,
    List.flatMap_map, encode]

end Silmaril.Proofs.Machine.BPF.Linux
