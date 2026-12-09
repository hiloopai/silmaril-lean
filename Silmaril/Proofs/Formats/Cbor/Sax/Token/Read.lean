module

public import Silmaril.Formats.Cbor.Sax.Token.Defs
import Silmaril.Formats.Cbor.Value.Thms

/-! # Byte accounting and replay of one preferred definite token -/

public section

namespace Silmaril.Proofs.Formats.Cbor.Sax.Token

open Silmaril.Formats.Cbor Silmaril.Formats.Cbor.Sax.Token

private theorem finishHead_bytes {b ext p} (h : finishHead b ext = some p) :
    p.bytes = b :: ext := by
  simp [finishHead, Option.bind_eq_some_iff] at h
  grind

theorem step_bytes {s x p} (h : step s x = some p) :
    p.bytes = (Progress.more s).bytes ++ [x] := by
  cases s with
  | start =>
    simp only [step] at h
    split at h
    · exact finishHead_bytes h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl
  | argument b k rev =>
    cases k with
    | zero => simpa [Progress.bytes] using finishHead_bytes h
    | succ k => cases h; simp [Progress.bytes]
  | payload text k rev =>
    cases k with
    | zero =>
      cases h
      cases text <;> simp [Progress.bytes, stringEvent, Event.encode]
    | succ k =>
      cases h
      simp [Progress.bytes, Nat.add_right_comm, Nat.add_assoc]

theorem read_append (p : Progress) (xs ys : List UInt8) :
    read p (xs ++ ys) = (read p xs).bind (fun q => read q ys) :=
  List.foldlM_append

private theorem read_nil (p : Progress) : read p [] = some p := rfl

private theorem read_cons (s : State) (x : UInt8) (xs : List UInt8) :
    read (.more s) (x :: xs) = (step s x).bind (fun q => read q xs) := rfl

theorem read_bytes {p q bs} (h : read p bs = some q) :
    q.bytes = p.bytes ++ bs := by
  induction bs generalizing p with
  | nil => cases h; simp
  | cons b bs ih =>
    cases p with
    | token e => contradiction
    | more s =>
      rw [read_cons, Option.bind_eq_some_iff] at h
      obtain ⟨_, hs, hr⟩ := h
      simp [ih hr, step_bytes hs]

private theorem read_argument (b x : UInt8) (xs rev : List UInt8) :
    read (.more (.argument b xs.length rev)) (x :: xs) =
      finishHead b (rev.reverse ++ x :: xs) := by
  induction xs generalizing x rev with
  | nil => simp [read_cons, step, read_nil]
  | cons y ys ih =>
    rw [read_cons]
    simpa [step] using ih y (x :: rev)

private theorem read_payload (text : Bool) (x : UInt8) (xs rev : List UInt8) :
    read (.more (.payload text xs.length rev)) (x :: xs) =
      some (.token (stringEvent text (rev.reverse ++ x :: xs))) := by
  induction xs generalizing x rev with
  | nil => simp [read_cons, step, read_nil]
  | cons y ys ih =>
    rw [read_cons]
    simpa [step] using ih y (x :: rev)

private theorem read_string (text : Bool) (xs : List UInt8) :
    read (payload text xs.length) xs = some (.token (stringEvent text xs)) := by
  cases xs with
  | nil => rfl
  | cons x xs => exact read_payload text x xs []

private theorem read_head {b : UInt8} {ext n}
    (h : readArg (b.toNat % 32) ext = some (n, [])) :
    read (.more .start) (b :: ext) = finishHead b ext := by
  rw [read_cons, step]
  by_cases ha : b.toNat % 32 < 24
  · simp [readArg, ha] at h
    simp [ha, h.2, read_nil]
  · cases hw : argWidth (b.toNat % 32) with
    | none => simp [readArg, ha, hw] at h
    | some k =>
      have hp : 0 < k := by unfold argWidth at hw; split at hw <;> simp_all <;> omega
      simp [readArg, ha, hw] at h
      have hl : ext.length = k := by omega
      subst k
      cases ext with
      | nil => contradiction
      | cons x xs => simp [ha, hw, read_argument]

private theorem read_complete {b : UInt8} {ext n p}
    (hr : readArg (b.toNat % 32) ext = some (n, []))
    (hok : ¬ (b.toNat / 32 = 7 ∧ b.toNat % 32 = 24 ∧ n < 32))
    (hv : interpret (b.toNat / 32) (b.toNat % 32) n = p)
    (hb : p.bytes = b :: ext) :
    read (.more .start) (b :: ext) = some p := by
  rw [read_head hr]
  simp [finishHead, hr, hok, hv, hb]

private theorem payload_bytes (text : Bool) (n : Nat) :
    (payload text n).bytes = encodeHead (if text then 3 else 2) n := by
  cases text <;> cases n <;> simp [payload, Progress.bytes, stringEvent, Event.encode]

private theorem read_preferred {mt n : Nat} (hm : mt < 7) (hn : n < 2 ^ 64) :
    read (.more .start) (encodeHead mt n) = some (interpret mt 0 n) := by
  obtain ⟨b, ext, he, hmt, _, hr⟩ := encodeHead_decode hm hn []
  rw [List.append_nil] at hr
  rw [he]
  refine read_complete hr (by omega) ?_ ?_

  all_goals
    have hmt' : mt = 0 ∨ mt = 1 ∨ mt = 2 ∨ mt = 3 ∨ mt = 4 ∨ mt = 5 ∨ mt = 6 := by omega
    rcases hmt' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hmt, interpret, ← he, payload_bytes] <;> rfl

private theorem read_simple (n : Nat) (hn : (Event.simple n).Bounded) :
    read (.more .start) (Event.simple n).encode = some (.token (.simple n)) := by
  simp only [Event.encode]
  split
  next h =>
    have hb : (UInt8.ofNat (224 + n)).toNat = 224 + n := by
      simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega
    have hm : (UInt8.ofNat (224 + n)).toNat / 32 = 7 := by omega
    have ha : (UInt8.ofNat (224 + n)).toNat % 32 = n := by omega
    apply read_complete (n := n)
    · rw [ha]; simp [readArg, h]
    · omega
    · rw [hm, ha]; simp [interpret, show n ≤ 24 by omega]
    · simp [Progress.bytes, Event.encode, h]
  next h =>
    have hb : 32 ≤ n ∧ n < 256 := by simp only [Event.Bounded] at hn; omega
    apply read_complete (n := n)
    · change readArg 24 [UInt8.ofNat n] = some (n, [])
      simp [readArg, argWidth, beNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb.2]
    · omega
    · rfl
    · simp [Progress.bytes, Event.encode, h]

private theorem read_float (w n : Nat) (hn : (Event.float w n).Bounded) :
    read (.more .start) (Event.float w n).encode = some (.token (.float w n)) := by
  obtain ⟨hw, hb⟩ := hn
  have hv : beNat (beBytes w n) = n := by rw [beNat_beBytes, Nat.mod_eq_of_lt hb]
  simp only [Event.encode]
  apply read_complete (n := n)
  · have hr : argWidth ((UInt8.ofNat (224 + floatAi w)).toNat % 32) = some w := by
      rcases hw with rfl | rfl | rfl <;> rfl
    have ha : ¬ (UInt8.ofNat (224 + floatAi w)).toNat % 32 < 24 := by
      rcases hw with rfl | rfl | rfl <;> decide
    rw [readArg, ite_eq_right ha, hr]
    simp [length_beBytes, List.take_of_length_le, hv]
  · rcases hw with rfl | rfl | rfl <;> simp [floatAi]
  · rcases hw with rfl | rfl | rfl <;> rfl
  · rfl

theorem read_encode (e : Event) (ht : IsToken e) (hb : e.Bounded) :
    read (.more .start) e.encode = some (.token e) := by
  cases e with
  | uint n => exact read_preferred (mt := 0) (by decide) hb
  | nint n => exact read_preferred (mt := 1) (by decide) hb
  | bytes bs =>
    rw [Event.encode, read_append, read_preferred (mt := 2) (by decide) hb]
    exact read_string false bs
  | text bs =>
    rw [Event.encode, read_append, read_preferred (mt := 3) (by decide) hb]
    exact read_string true bs
  | beginArray len =>
    cases len with
    | none => contradiction
    | some n => exact read_preferred (mt := 4) (by decide) hb
  | beginMap len =>
    cases len with
    | none => contradiction
    | some n => exact read_preferred (mt := 5) (by decide) hb
  | tag n => exact read_preferred (mt := 6) (by decide) hb
  | simple n => exact read_simple n hb
  | float w n => exact read_float w n hb
  | _ => contradiction

/-- The original length of an unfinished payload still fits the argument width. -/
private def Safe : Progress → Prop
  | .more (.payload _ k rev) => rev.length + k + 1 < 2 ^ 64
  | .more _ => True
  | .token e => IsToken e ∧ e.Bounded

private theorem safe_payload (t : Bool) {n} (h : n < 2 ^ 64) : Safe (payload t n) := by
  cases n with
  | zero => cases t <;> simp [payload, stringEvent, Safe, IsToken, Event.Bounded]
  | succ k => simpa [payload, Safe] using h

private theorem safe_interpret {mt ai n ext r} (hm : mt < 8)
    (hr : readArg ai ext = some (n, r)) (hok : ¬ (mt = 7 ∧ ai = 24 ∧ n < 32)) :
    Safe (interpret mt ai n) := by
  obtain ⟨hn, hw⟩ := readArg_bound hr
  have casesMt : mt = 0 ∨ mt = 1 ∨ mt = 2 ∨ mt = 3 ∨ mt = 4 ∨ mt = 5 ∨ mt = 6 ∨ mt = 7 := by
    omega
  rcases casesMt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try first | exact ⟨trivial, hn⟩ | exact safe_payload _ hn
  simp only [interpret]
  split
  next ha =>
    refine ⟨trivial, ?_⟩
    by_cases h : ai < 24
    · simp [readArg, h] at hr
      exact Or.inl (by omega)
    · have : ai = 24 := by omega
      subst ai
      exact Or.inr ⟨by omega, by simpa using hw (by decide)⟩
  next ha =>
    refine ⟨trivial, ?_, ?_⟩
    · unfold aiWidth; split <;> simp
    · simpa [show ai ≠ 24 by omega] using hw (by omega)

private theorem safe_head {b ext p} (h : finishHead b ext = some p) : Safe p := by
  simp only [finishHead] at h
  obtain ⟨⟨n, r⟩, hr, hp⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hp
  split at hp
  · contradiction
  next hok =>
    split at hp
    · cases hp
      exact safe_interpret (by have := b.toNat_lt; omega) hr hok
    · contradiction

private theorem safe_step {s x p} (hs : Safe (.more s)) (h : step s x = some p) : Safe p := by
  cases s with
  | start =>
    simp only [step] at h
    split at h
    · exact safe_head h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
  | argument b k rev =>
    cases k with
    | zero => exact safe_head h
    | succ k => cases h; trivial
  | payload t k rev =>
    cases k <;> cases h <;> cases t <;>
      simp [Safe, stringEvent, Event.Bounded, IsToken] at hs ⊢ <;> omega

private theorem safe_read {bs p q} (hp : Safe p) (h : read p bs = some q) : Safe q := by
  induction bs generalizing p with
  | nil => cases h; exact hp
  | cons b bs ih =>
    cases p with
    | token e => contradiction
    | more s =>
      rw [read_cons, Option.bind_eq_some_iff] at h
      obtain ⟨_, hs, hr⟩ := h
      exact ih (safe_step hp hs) hr

theorem read_iff (bs : List UInt8) (e : Event) :
    read (.more .start) bs = some (.token e) ↔ IsToken e ∧ e.Bounded ∧ bs = e.encode := by
  constructor
  · intro h
    obtain ⟨ht, hb⟩ := safe_read (p := .more .start) trivial h
    exact ⟨ht, hb, (read_bytes h).symm⟩
  · rintro ⟨ht, hb, rfl⟩
    exact read_encode e ht hb

end Silmaril.Proofs.Formats.Cbor.Sax.Token

end
