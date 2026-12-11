module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Memory
public import Silmaril.Proofs.Machine.X86.SqliteVarint.Put
public import Silmaril.Proofs.Machine.X86.SqliteVarint.Get
public import Silmaril.Proofs.Machine.X86.SqliteVarint.Length

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86 Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)
open Short (Call)

variable {s t : Codec.State} {m u : Memory} {c : Call} {x : UInt64}

private theorem report {es n} (codec : sp c = 72) (hn : n = 1 ∨ n = 2)
    (h : Path 16 (start c) m es n u) (rep : Represents t u)
    (size : t.bytes.size = s.bytes.size) (events : t.events.toList = s.events.toList ++ es) :
    Reports c s m n.toNat.toUInt64 t u := by
  obtain ⟨fs, z, hr, hm, hip, hsp, hax, he⟩ := h
  cases c with
  | length _ => cases codec
  | put _ =>
    refine ⟨fs, z, hr, hm, hip, hsp, ?_, rep, size, es, he, events⟩
    simp only [returned, eax, hax]; rcases hn with rfl | rfl <;> rfl
  | get =>
    refine ⟨fs, z, hr, hm, hip, hsp, ?_, rep, size, es, he, events⟩
    simp only [returned, hax]; rcases hn with rfl | rfl <;> rfl

private theorem valid : layout.valid = true := rfl

private theorem put (short : x.toNat < 16384) (r : Represents s m) (hl : Slot s 72 4096) :
    ∃ n t u, Reports (.put x) s m n t u ∧ Short.putSpec x s layout = .ok (n, t) ∧ Input .get t := by
  by_cases lo : x.toNat < 128
  · let e := putB 16 x.toNat
    have small : x.toNat < 256 := by omega
    obtain ⟨u, w, v, ru⟩ := writeB r (.inl rfl) small
    have link := readSlot ru (slot_store hl (by simp [putB])) (.inr rfl)
    have b : byteWord x.toBitVec = BitVec.ofNat 64 x.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [byteNat]; change x.toNat % 256 = x.toNat % 2^64; omega
    refine ⟨1, stored s e, u, ?_, ?_, ?_⟩
    · have path := putOne lo (b ▸ w) v link
      exact report (c := .put x) rfl (.inl rfl) path ru (by simp [stored]) (by simp [stored, e])
    · have hw := storeB r (.inl rfl) small
      simp [Short.putSpec, valid, lo, show layout.buffer = 16 from rfl, hw, e]
    · apply Input.one x.toNat.toUInt8
      · have h := patch_in s.bytes 16 1 x.toNat 0 (by decide) (by have := r.size; omega)
        change (patch s.bytes 16 1 x.toNat)[16]?.join = _
        simpa using congrArg Option.join h
      · change x.toNat % 256 < 128; omega
  · let a := 128 + x.toNat / 128
    let b := x.toNat % 128
    have ha : a < 256 := by unfold a; omega
    have hb : b < 256 := by unfold b; omega
    let t := stored s (putB 17 b)
    obtain ⟨mid, w, v, rm⟩ := writeB r (.inr rfl) hb
    obtain ⟨u, w', v', ru⟩ := writeB rm (.inl rfl) ha
    have slot : Slot t 72 4096 := slot_store hl (by simp [putB])
    have link := readSlot ru (slot_store slot (by simp [putB])) (.inr rfl)
    refine ⟨2, stored t (putB 16 a), u, ?_, ?_, ?_⟩
    · have path := putTwo (by omega) short w v w' v' link
      exact report (c := .put x) rfl (.inr rfl) path ru (by simp [stored, t]) (by simp [stored, t, a, b])
    · have h1 := storeB r (.inr rfl) hb
      have h2 := storeB rm (.inl rfl) ha
      simp [Short.putSpec, valid, lo, show layout.buffer = 16 from rfl, a, b, t] at h1 h2 ⊢
      rw [h1]; change (Codec.store layout _ 16 1 _).bind _ = _; rw [h2]; rfl
    · have size := r.size
      apply Input.two a.toUInt8 b.toUInt8
      · have h := patch_in t.bytes 16 1 a 0 (by decide) (by have := rm.size; simp [t, stored]; omega)
        change (patch t.bytes 16 1 a)[16]?.join = _
        simpa using congrArg Option.join h
      · change 128 ≤ a % 256; unfold a; omega
      · change (patch t.bytes 16 1 a)[17]?.join = _
        rw [patch_out _ _ _ _ _ (by omega)]
        change (patch s.bytes 17 1 b)[17]?.join = _
        simpa using congrArg Option.join (patch_in s.bytes 17 1 b 0 (by decide) (by omega))
      · change b % 256 < 128; unfold b; omega

private theorem stillGet (h : Input .get s) {v : Nat}
    (bytes : t.bytes = patch s.bytes 32 8 v) : Input .get t := by
  have h16 : t.bytes[16]? = s.bytes[16]? := by rw [bytes, patch_out _ _ _ _ _ (by omega)]
  have h17 : t.bytes[17]? = s.bytes[17]? := by rw [bytes, patch_out _ _ _ _ _ (by omega)]
  cases h with
  | one a ha lo => exact .one a (by rw [h16, ha]) lo
  | two a b ha hi hb lo => exact .two a b (by rw [h16, ha]) hi (by rw [h17, hb]) lo

attribute [local irreducible] patch
private theorem bindOK {α β : Type} (a : α) (f : α → Except Codec.Fault β) :
    (Except.ok a >>= f) = f a := rfl

private theorem get (input : Input .get s) (r : Represents s m) (hl : Slot s 72 4096) :
    ∃ n t u, Reports .get s m n t u ∧ Short.getSpec s layout = .ok (n, t) ∧ Input .get t := by
  cases copy : input with
  | one a ha lo =>
    let t := loaded s (getB 16 a.toNat)
    have rt : Represents t m := rep_load r
    have size : a.toNat < 2^64 := by omega
    obtain ⟨u, w, v, ru⟩ := writeW rt size
    have link := readSlot ru (slot_store (s := t) hl (by simp [putW])) (.inr rfl)
    have path := getOne (a := a.toBitVec) lo (readByte r (.inl rfl) ha) w v link
    refine ⟨1, stored t (putW a.toNat), u, ?_, ?_, stillGet (t := stored t (putW a.toNat)) (v := a.toNat) input rfl⟩
    · exact report (c := .get) rfl (.inl rfl) path ru (by simp [stored, t, loaded])
        (by simp [stored, t, loaded])
    · have h1 := loadB r (.inl rfl) ha
      have h2 := storeW rt size
      simp [Short.getSpec, bindOK, valid, show layout.buffer = 16 from rfl, show layout.result = 32 from rfl,
        h1, lo, t] at h2 ⊢
      rw [h2]
  | two a b ha hi hb lo =>
    let t := loaded s (getB 16 a.toNat)
    let q := loaded t (getB 17 b.toNat)
    let val := (a.toNat - 128) * 128 + b.toNat
    have rt : Represents t m := rep_load r
    have rq : Represents q m := rep_load rt
    have size : val < 2^64 := by unfold val; have := a.toNat_lt; omega
    obtain ⟨u, w, v, ru⟩ := writeW rq size
    have link := readSlot ru (slot_store (s := q) hl (by simp [putW])) (.inr rfl)
    have path := getTwo (a := a.toBitVec) (b := b.toBitVec) hi lo
      (readByte r (.inl rfl) ha) (readByte r (.inr rfl) hb) w v link
    refine ⟨2, stored q (putW val), u, ?_, ?_, stillGet (t := stored q (putW val)) (v := val) input rfl⟩
    · exact report (c := .get) rfl (.inr rfl) path ru (by simp [stored, t, q, loaded])
        (by simp [stored, t, q, val, loaded])
    · have h1 := loadB r (.inl rfl) ha
      have h2 := loadB rt (.inr rfl) hb
      have h3 := storeW rq size
      simp [Short.getSpec, bindOK, valid, show layout.buffer = 16 from rfl, show layout.result = 32 from rfl,
        h1, show ¬a.toNat < 128 by omega, t, q, val] at h2 h3 ⊢
      rw [h2]; change (Codec.store layout _ 32 8 _).bind _ = _; rw [h3]; rfl

theorem allowed (h : Ready c s) : c.allowed s layout := by
  obtain ⟨base, _, _, input⟩ := h
  cases input with
  | length => trivial
  | put short => exact short
  | one a ha lo =>
    intro c d hc _
    simp [Short.byteAt?, base, layout, ha] at hc
    exact .inl (hc ▸ lo)
  | two a b ha hi hb lo =>
    intro c d _ hd
    simp [Short.byteAt?, base, layout, hb] at hd
    exact .inr (hd ▸ lo)

/-- No specification success premise: construct every access and the pop. -/
theorem physical (h : Ready c s) (r : Represents s m) :
    ∃ n t u, Reports c s m n t u ∧ Short.callSpec c s layout = .ok (n, t) ∧
      (Input .get s ∨ sp c = 72 → Input .get t) := by
  cases c with
  | length x =>
    have link : Linked m 0x1234 := by
      have hread := readSlot r (p := 8) (v := 0x1234) h.2.2.1 (.inl rfl)
      simp [Linked, hread]
    obtain ⟨fs, z, hr, acc, hip, hsp, hm, hy, _⟩ :=
      length_agrees x (start (.length x)) m 0x1234 rfl rfl rfl link
    refine ⟨measured x, s, m, ⟨fs, z, hr, hm, hip, hsp, hy, r, rfl, acc, rfl⟩, rfl, ?_⟩
    simp [sp]
  | put x =>
    obtain ⟨n, t, u, hr, hs, hg⟩ := put (allowed h) r h.2.2.1
    exact ⟨n, t, u, hr, hs, fun _ => hg⟩
  | get =>
    obtain ⟨n, t, u, hr, hs, hg⟩ := get h.2.2.2 r h.2.2.1
    exact ⟨n, t, u, hr, hs, fun _ => hg⟩

private theorem tape_unique {xs ys : List Codec.Event}
    (h : xs.map Access.data ++ [.pop] = ys.map Access.data ++ [.pop]) : xs = ys :=
  (List.map_inj_right (fun _ _ eq => Access.data.inj eq)).mp (List.append_cancel_right h)

theorem reports_unique {n n' t' u'} (h : Reports c s m n t u) (h' : Reports c s m n' t' u') :
    (n, t, u) = (n', t', u') := by
  obtain ⟨fs, z, hz, rfl, _, _, rfl, r, sz, tape⟩ := h
  obtain ⟨gs, w, hw, rfl, _, _, rfl, r', sz', tape'⟩ := h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hz.symm.trans hw))
  have bytes := uniqueBytes r r' (sz.trans sz'.symm)
  have base := r.base.trans r'.base.symm
  have events : t.events = t'.events := by
    cases c with
    | length _ => exact tape.2.trans tape'.2.symm
    | put _ | get =>
      obtain ⟨xs, hx, ex⟩ := tape
      obtain ⟨ys, hy, ey⟩ := tape'
      rw [tape_unique (hx.symm.trans hy)] at ex
      exact Array.toList_inj.mp (ex.trans ey.symm)
  cases t; cases t'; cases bytes; cases base; cases events; rfl

theorem report_spec (h : Ready c s) (rep : Represents s m) {n}
    (ran : Reports c s m n t u) : Short.callSpec c s layout = .ok (n, t) := by
  obtain ⟨n', t', u', ran', hs, _⟩ := physical h rep
  obtain ⟨rfl, he⟩ := Prod.mk.inj (reports_unique ran ran')
  obtain ⟨rfl, _⟩ := Prod.mk.inj he
  exact hs

theorem call_spec (h : Ready c s) (y : Monotonicity.Reply) :
    native c s layout y ↔ y = Short.callSpec c s layout := by
  constructor
  · rintro ⟨_, m, n, t, u, r, ran, rfl⟩
    exact (report_spec h r ran).symm
  · intro eq
    obtain ⟨m, r⟩ := representable h.1 h.2.1
    obtain ⟨n, t, u, ran, hs, _⟩ := physical h r
    exact ⟨rfl, m, n, t, u, r, ran, eq.trans hs⟩

end Silmaril.Proofs.Machine.X86.SqliteVarint
