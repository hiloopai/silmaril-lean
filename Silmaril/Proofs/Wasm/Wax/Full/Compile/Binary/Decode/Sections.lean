module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Sections.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs

public section

/-! # Section framing: readback of the writer's framing -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary Silmaril.Wasm.Wax.Full.Binary.Decode

theorem uleb_ne_nil (n : Nat) : uleb n ≠ [] := by
  rw [uleb]; split <;> simp

theorem uleb_length_le (k n : Nat) (hk : 0 < k) (h : n < 2 ^ (7 * k)) : (uleb n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hn : n < 128
    · rw [uleb]; simp [hn]
    · rw [uleb]; simp only [hn, ↓reduceIte, List.length_cons]
      have hk0 : k ≠ 0 := by
        rintro rfl
        have : n < 128 := by simpa using h
        omega
      have h2 : n / 128 < 2 ^ (7 * k) := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have : 2 ^ (7 * (k + 1)) = 2 ^ (7 * k) * 128 := by
          rw [show 7 * (k + 1) = 7 * k + 7 by omega, Nat.pow_add]
        omega
      have := ih (n / 128) (by omega) h2
      omega

theorem uleb?_uleb (k n : Nat) (r : List UInt8) (h : (uleb n).length ≤ k) :
    uleb? k (uleb n ++ r) = some (n, r) := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    by_cases hn : n < 128
    · have e : uleb n = [n.toUInt8] := by rw [uleb]; simp only [hn, ↓reduceIte]
      rw [e] at h ⊢
      cases k with
      | zero => simp at h
      | succ k =>
        have hb : n.toUInt8.toNat = n := by rw [Nat.toUInt8, UInt8.toNat_ofNat']; omega
        simp [uleb?, hb, hn]
    · have e : uleb n = (128 + n % 128).toUInt8 :: uleb (n / 128) := by rw [uleb]; simp only [hn, ↓reduceIte]
      rw [e] at h ⊢
      cases k with
      | zero => simp at h
      | succ k =>
        have hb : ((128 + n % 128).toUInt8).toNat = 128 + n % 128 := by
          rw [Nat.toUInt8, UInt8.toNat_ofNat']; omega
        simp only [List.length_cons] at h
        simp only [List.cons_append, uleb?, hb, show ¬ (128 + n % 128 < 128) by omega,
          ite_false, ih (n / 128) (by omega) k (by omega), Option.map_some, Option.some.injEq,
          Prod.mk.injEq, and_true]
        omega

theorem uleb?_length {k : Nat} {bs : List UInt8} {n : Nat} {r : List UInt8}
    (h : uleb? k bs = some (n, r)) : r.length < bs.length := by
  induction k generalizing bs n r with
  | zero => simp [uleb?] at h
  | succ k ih =>
    cases bs with
    | nil => simp [uleb?] at h
    | cons b bs =>
      simp only [uleb?] at h
      split at h
      · cases h; simp
      · cases hk : uleb? k bs with
        | none => rw [hk] at h; cases h
        | some p =>
          rw [hk] at h
          cases h
          have := ih hk
          simp; omega

/-- The section layer reads back any concatenation of frames whose ids are bytes and
whose payloads fit a `u32` size. -/
theorem splitSections_frames (ss : List (Nat × List UInt8))
    (h : ∀ s ∈ ss, s.1 < 256 ∧ s.2.length < 2 ^ 32) (fuel off : Nat)
    (hf : ss.length ≤ fuel) :
    (splitSections fuel off (ss.flatMap frame)).map (·.map fun r => (r.id, r.payload)) =
      .ok ss := by
  induction ss generalizing fuel off with
  | nil => cases fuel <;> simp [splitSections, Except.map]
  | cons s ss ih =>
    obtain ⟨id, p⟩ := s
    obtain ⟨hid, hp⟩ := h _ List.mem_cons_self
    simp only at hid hp
    have hrest : ∀ s ∈ ss, s.1 < 256 ∧ s.2.length < 2 ^ 32 := fun s hs => h s (List.mem_cons_of_mem _ hs)
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hl : (uleb p.length).length ≤ 5 :=
        uleb_length_le 5 _ (by omega)
          (Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [List.flatMap_cons, frame, List.cons_append, splitSections, List.append_assoc]
      rw [uleb?_uleb 5 _ _ hl]
      simp only [show ¬ (p.length ≥ 2 ^ 32) by omega, ite_false, List.length_append,
        show ¬ (p.length + (ss.flatMap frame).length < p.length) by omega,
        List.drop_left, List.take_left]
      have := ih hrest fuel (off + 1 + ((uleb p.length).length + (p.length +
        (ss.flatMap frame).length) - (p.length + (ss.flatMap frame).length)) + p.length)
        (by simp at hf; omega)
      cases hs : splitSections fuel _ (ss.flatMap frame) with
      | error e => rw [hs] at this; cases this
      | ok l =>
        rw [hs] at this
        simp only [Except.map] at this ⊢
        cases this
        simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hid]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary in
theorem sect_ok {id : Nat} {c : Enc Unit} {s s' : Out}
    (h : (sect id c).run s = .ok ((), s')) :
    ∃ o : Out, run c = .ok o ∧ o.bytes.size < 2 ^ 32 ∧
      s'.bytes.toList = s.bytes.toList ++ Decode.frame (id, o.bytes.toList) := by
  simp only [sect, sub] at h
  cases hc : run c with
  | error e =>
    simp [hc, _root_.Silmaril.Wasm.Wax.Full.Binary.fail, StateT.run, bind, StateT.bind, throw,
      throwThe, MonadExceptOf.throw, StateT.lift, Except.bind] at h
  | ok o =>
    by_cases hs : o.bytes.size < 4294967296
    · simp [hc, StateT.run, bind, StateT.bind, pure, StateT.pure, byte, bytes,
        _root_.Silmaril.Wasm.Wax.Full.Binary.u32, u32?, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, Except.bind, Except.pure, hs] at h
      subst h
      exact ⟨o, rfl, hs, by simp [Decode.frame, Nat.toUInt8]⟩
    · simp [hc, StateT.run, bind, StateT.bind, pure, StateT.pure, byte, bytes,
        _root_.Silmaril.Wasm.Wax.Full.Binary.u32, u32?, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, Except.bind, Except.pure, hs, _root_.Silmaril.Wasm.Wax.Full.Binary.fail]
        at h
      have ht : ∀ (m : String) (st : Out),
          (throw m : StateT Out (Except String) Unit) st = .error m := fun _ _ => rfl
      rw [ht] at h
      cases h

open Silmaril.Wasm.Wax.Full.Binary in
theorem forM_sect_ok (l : List (Nat × Enc Unit)) {s s' : Out}
    (h : (l.forM fun p => sect p.1 p.2).run s = .ok ((), s')) :
    ∃ qs : List (Nat × List UInt8),
      l.mapM (fun p => (run p.2).map fun o => (p.1, o.bytes.toList)) = .ok qs ∧
      (∀ q ∈ qs, q.2.length < 2 ^ 32) ∧
      s'.bytes.toList = s.bytes.toList ++ qs.flatMap Decode.frame := by
  induction l generalizing s with
  | nil =>
    simp [List.forM, StateT.run, pure, StateT.pure, Except.pure] at h
    subst h; exact ⟨[], by simp [List.mapM, List.mapM.loop, pure, Except.pure], by simp, by simp⟩
  | cons p l ih =>
    simp only [List.forM, StateT.run, bind, StateT.bind, Except.bind] at h
    cases h₁ : sect p.1 p.2 s with
    | error e => rw [h₁] at h; cases h
    | ok r =>
      rw [h₁] at h
      obtain ⟨u, s₁⟩ := r
      obtain ⟨o, ho, hsz, hb⟩ := sect_ok (c := p.2) (id := p.1) h₁
      obtain ⟨qs, hq, hlen, hb'⟩ := ih h
      refine ⟨(p.1, o.bytes.toList) :: qs, ?_, ?_, ?_⟩
      · rw [List.mapM_cons, hq, ho]; rfl
      · intro q hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · simpa using hsz
        · exact hlen q hq'
      · rw [hb', hb]; simp

open Silmaril.Wasm.Wax.Full.Binary in
theorem length_le_flatMap_frame (qs : List (Nat × List UInt8)) :
    qs.length ≤ (qs.flatMap Decode.frame).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (Decode.frame q).length := by simp [Decode.frame]
    omega

open Silmaril.Wasm.Wax.Full.Binary in
theorem mapM_fst {l : List (Nat × Enc Unit)} {qs : List (Nat × List UInt8)}
    (h : l.mapM (fun p => (run p.2).map fun o => (p.1, o.bytes.toList)) = .ok qs) :
    qs.map (·.1) = l.map (·.1) := by
  induction l generalizing qs with
  | nil => simp [List.mapM, List.mapM.loop, pure, Except.pure] at h; subst h; rfl
  | cons p l ih =>
    rw [List.mapM_cons] at h
    cases hr : run p.2 with
    | error e => rw [hr] at h; simp [Except.map, bind, Except.bind] at h
    | ok o =>
      cases hm : l.mapM (fun p => (run p.2).map fun o => (p.1, o.bytes.toList)) with
      | error e => rw [hr, hm] at h; simp [Except.map, bind, Except.bind] at h
      | ok qs' =>
        rw [hr, hm] at h
        simp [Except.map, bind, Except.bind, pure, Except.pure] at h
        subst h
        simp [ih hm]

open Silmaril.Wasm.Wax.Full.Binary in
/-- The section-layer readback law: a module written as the header followed by
sections reads back, through `splitModule`, as exactly the ids and contents the
sections were written with. -/
theorem splitModule_write (l : List (Nat × Enc Unit)) (hl : ∀ p ∈ l, p.1 < 256) {o : Out}
    (h : (do bytes Decode.header; l.forM fun p => sect p.1 p.2 : Enc Unit).run {} = .ok ((), o)) :
    ∃ qs : List (Nat × List UInt8),
      l.mapM (fun p => (run p.2).map fun o => (p.1, o.bytes.toList)) = .ok qs ∧
      (Decode.splitModule o.bytes.toList).map (·.map fun r => (r.id, r.payload)) = .ok qs := by
  simp only [StateT.run, bind, StateT.bind, Except.bind, bytes, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure] at h
  obtain ⟨qs, hq, hlen, hb⟩ := forM_sect_ok l h
  refine ⟨qs, hq, ?_⟩
  have hids : ∀ q ∈ qs, q.1 < 256 ∧ q.2.length < 2 ^ 32 := by
    intro q hqm
    refine ⟨?_, hlen q hqm⟩
    have : q.1 ∈ l.map (·.1) := by rw [← mapM_fst hq]; exact List.mem_map_of_mem hqm
    obtain ⟨p, hp, hpq⟩ := List.mem_map.mp this
    rw [← hpq]; exact hl p hp
  have e : o.bytes.toList = Decode.header ++ qs.flatMap Decode.frame := by rw [hb]; simp
  have hf := length_le_flatMap_frame qs
  have := splitSections_frames qs hids ((qs.flatMap Decode.frame).length) 8 hf
  rw [e]
  simp only [Decode.splitModule, Decode.header, List.length_append] at this ⊢
  simpa [show ¬ (8 + (List.map (fun a => (Decode.frame a).length) qs).sum < 8) by omega]
    using this

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
