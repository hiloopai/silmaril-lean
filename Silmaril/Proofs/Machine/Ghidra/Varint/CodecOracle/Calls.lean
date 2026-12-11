module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Paths
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Memory

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs

open Codec (State)
open Short (Call)

private theorem valid : layout.valid = true := by decide

private theorem finish {c : Call} {s t : State} {pc v : Nat} {p : Path}
    (sel : select c s = some (pc, p, v)) (ok : checks image pc p.rows)
    (link : groups (p.rows.drop (p.rows.length - 1)) v = [pop])
    (start : Backing s) (done : Backing t)
    (effects : advance (groups p.rows.dropLast v) s = some t) :
    invoke c s = some (p.count.toUInt64, t) := by
  have exactBytes : (image == snapshotBytes) = true := beq_iff_eq.mpr image_eq
  simp [invoke, invokeOn, sel, retire, exactBytes, start.1, done.2.2, ok, link, effects]
  rfl

private theorem put_byte (s : State) (p v : Nat) (h : Backing s)
    (hp : p < 40) (hv : v < 256) :
    (written s p 1 v).bytes[p]? = some (some v.toUInt8) := by
  have hb : p < s.bytes.size := by have := h.2.1; omega
  simp [written, write, scatter_byte p v hv, hb]

public theorem put (x : UInt64) (s : State) (hx : x.toNat < 16384) (h : Backing s) :
    ∃ n t, invoke (.put x) s = some (n, t) ∧ Short.putSpec x s layout = .ok (n, t) ∧
      Backing t ∧ Input .get t := by
  by_cases small : x.toNat < 128
  · let t := written s 16 1 x.toNat
    have ht : Backing t := written_backing s 16 1 _ h (by decide)
    obtain ⟨effect, store⟩ := byte_eq s 16 x.toNat h (.inl rfl) (by omega)
    refine ⟨1, t, ?_, ?_, ht, .one _ (put_byte s 16 _ h (by decide) (by omega)) ?_⟩
    · apply finish (p := put1) (v := x.toNat) (by simp [select, small]) fetch.1
        (slot _).1 h ht
      simp [put_one _ small, advance, effect, t]
    · simp only [Short.putSpec, valid, ↓reduceIte, small, show layout.buffer = 16 from rfl, store]
      rfl
    · simp; omega
  · let lo := x.toNat % 128
    let hi := 128 + x.toNat / 128
    have hl : lo < 128 := by unfold lo; omega
    have hh : 128 ≤ hi ∧ hi < 256 := by unfold hi; omega
    let u := written s 17 1 lo
    let t := written u 16 1 hi
    have hu : Backing u := written_backing s 17 1 _ h (by decide)
    have ht : Backing t := written_backing u 16 1 _ hu (by decide)
    obtain ⟨e₁, st₁⟩ := byte_eq s 17 lo h (.inr rfl) (by omega)
    obtain ⟨e₂, st₂⟩ := byte_eq u 16 hi hu (.inl rfl) hh.2
    have first : t.bytes[16]? = some (some hi.toUInt8) := put_byte u 16 _ hu (by decide) hh.2
    have second : t.bytes[17]? = some (some lo.toUInt8) := by
      have w := put_byte s 17 lo h (by decide) (by omega)
      simpa [t, u, written, scatter_byte 16 hi hh.2, write] using w
    refine ⟨2, t, ?_, ?_, ht, .two _ _ first (by simp; omega) second (by simp; omega)⟩
    · apply finish (p := put2) (v := x.toNat) (by simp [select, small, hx]) fetch.2.1
        (slot _).2.1 h ht
      rw [put_two _ hx]
      change advance [[⟨.write, 17, lo⟩], [⟨.write, 16, hi⟩]] s = _
      simp only [advance, e₁, Option.bind_some]
      exact congrArg (Option.bind · some) e₂
    · simp only [Short.putSpec, valid, ↓reduceIte, small]
      change (Codec.store layout s 17 1 lo >>= fun u =>
        Codec.store layout u 16 1 hi >>= fun t => pure (2, t)) = _
      rw [st₁]
      change (Codec.store layout u 16 1 hi >>= fun t => pure (2, t)) = _
      rw [st₂]
      rfl

private theorem input_written {s : State} (v : Nat) (h : Input .get s) :
    Input .get (written s 32 8 v) := by
  have same (i : Nat) (hi : i < 32) : (written s 32 8 v).bytes[i]? = s.bytes[i]? := by
    simp only [written]
    exact (unchanged (scatter .write 32 8 v) s i (by
      intro b hb
      simp only [scatter, List.mem_map] at hb
      obtain ⟨j, _, rfl⟩ := hb
      change 32+j ≠ i
      omega)).2
  cases h with
  | one a ha lo => exact .one a ((same 16 (by decide)).trans ha) lo
  | two a b ha hi hb lo =>
    exact .two a b ((same 16 (by decide)).trans ha) hi ((same 17 (by decide)).trans hb) lo

public theorem get (s : State) (hs : Input .get s) (h : Backing s) :
    ∃ n t, invoke .get s = some (n, t) ∧ Short.getSpec s layout = .ok (n, t) ∧
      Backing t ∧ Input .get t := by
  cases hs with
  | one a ha lo =>
    let u := readAt s 16 a.toNat
    let t := written u 32 8 a.toNat
    obtain ⟨e₁, ld⟩ := read_eq s 16 a h (.inl rfl) ha
    obtain ⟨e₂, st⟩ := word_eq u a.toNat h (by omega)
    have ht : Backing t := written_backing u 32 8 _ h (by decide)
    refine ⟨1, t, ?_, ?_, ht, input_written _ (.one a ha lo)⟩
    · apply finish (p := get1) (v := a.toNat) (by simp [select, ha, lo])
        fetch.2.2.1 (slot _).2.2.1 h ht
      simp only [get_one _ lo, advance, e₁, Option.bind_some]
      exact congrArg (Option.bind · some) e₂
    · simp only [Short.getSpec, valid, ↓reduceIte, show layout.buffer = 16 from rfl,
        ld, bind, Except.bind, lo, show layout.result = 32 from rfl]
      change (Codec.store layout u 32 8 _ >>= fun t => pure (1, t)) = _
      rw [st]
      rfl
  | two a b ha hi hb lo =>
    let v := (a.toNat - 128) * 128 + b.toNat
    have hv : v < 16384 := by have := a.toNat_lt; unfold v; omega
    have a' : 128 + v / 128 = a.toNat := by unfold v; omega
    have b' : v % 128 = b.toNat := by unfold v; omega
    have high : ¬ a.toNat < 128 := by omega
    let u := readAt s 16 a.toNat
    let w := readAt u 17 b.toNat
    let t := written w 32 8 v
    obtain ⟨e₁, ld₁⟩ := read_eq s 16 a h (.inl rfl) ha
    obtain ⟨e₂, ld₂⟩ := read_eq u 17 b h (.inr rfl) hb
    obtain ⟨e₃, st⟩ := word_eq w v h hv
    have ht : Backing t := written_backing w 32 8 _ h (by decide)
    refine ⟨2, t, ?_, ?_, ht, input_written _ (.two a b ha hi hb lo)⟩
    · apply finish (p := get2) (v := v) (by simp [select, ha, hb, high, lo, v])
        fetch.2.2.2 (slot _).2.2.2 h ht
      rw [get_two v hv, a', b']
      simp only [advance, e₁, Option.bind_some]
      change (transfer u [⟨.read, 17, b.toNat⟩]).bind _ = _
      rw [e₂]
      exact congrArg (Option.bind · some) e₃
    · simp only [Short.getSpec, valid, ↓reduceIte, show layout.buffer = 16 from rfl,
        ld₁, bind, Except.bind, high, show layout.result = 32 from rfl]
      simp only [show readAt s 16 a.toNat = u from rfl, show 16 + 1 = 17 from rfl, ld₂]
      change (Codec.store layout w 32 8 v >>= fun t => pure (2, t)) = _
      rw [st]
      rfl

public theorem allowed {c : Call} {s : State} (h : Backing s) (input : Input c s) :
    c.allowed s layout := by
  cases input with
  | put short => exact short
  | one a ha lo =>
    simp [Call.allowed, Short.shortInput, Short.byteAt?, layout, h.1, ha]
    exact fun _ _ eq _ => .inl (eq ▸ lo)
  | two a b ha _ hb lo =>
    simp [Call.allowed, Short.shortInput, Short.byteAt?, layout, h.1, ha, hb, lo]

public theorem calls {c : Call} {s : State} (h : Backing s) (input : Input c s) :
    ∃ n t, invoke c s = some (n, t) ∧ Short.callSpec c s layout = .ok (n, t) ∧
      Backing t ∧ Input .get t := by
  cases c with
  | length _ => cases input
  | put x => cases input with | put hx => exact put x s hx h
  | get => exact get s input h

end Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs
