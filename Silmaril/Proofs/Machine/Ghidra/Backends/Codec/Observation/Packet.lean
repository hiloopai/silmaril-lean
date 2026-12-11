module

public import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs

open Varint.Codec

private theorem region_same {l : Layout} {s : State} {a : Nat} {k : Kind} {tag : Tag}
    (h : region l s k a 1 = .ok tag) (t : State) (k' : Kind)
    (hb : t.base = s.base) (hn : t.bytes.size = s.bytes.size) :
    region l t k' a 1 = .ok tag := by
  simp only [region, hb, hn] at h ⊢
  repeat' split at h
  all_goals first | contradiction | simp_all only [Bool.false_eq_true, ↓reduceIte]

private theorem inside {l : Layout} {s : State} {a : Nat} {k : Kind} {tag : Tag}
    (h : region l s k a 1 = .ok tag) : a - s.base < s.bytes.size := by
  simp only [region] at h
  split at h
  · rename_i bounds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    omega
  · contradiction

/-- Any history can precede the next read, so the guarantee can be used
repeatedly while the byte image and layout stay fixed. -/
public theorem store_read {l : Layout} {s t : State} {a v : Nat}
    (h : store l s a 1 v = .ok t) :
    ∃ tag, region l s .store a 1 = .ok tag ∧ ∀ history : Array Event,
      load l { t with events := history } a =
        .ok (v % 256, { t with events := history.push ⟨.load, tag, a, 1, v % 256⟩ }) := by
  cases loc : region l s .store a 1 with
  | error e => simp [store, loc, bind, Except.bind] at h
  | ok tag =>
    refine ⟨tag, rfl, ?_⟩
    intro history
    simp [store, loc, bind, Except.bind, pure, Except.pure] at h
    have ok : region l { t with events := history } .load a 1 = .ok tag :=
      region_same loc _ _ (by rw [← h]) (by rw [← h]; simp)
    unfold load
    rw [ok]
    subst t
    simp [bind, Except.bind, pure, Except.pure, Array.getElem?_setIfInBounds_self_of_lt (inside loc)]

private def computed (r : Regs) (a b c : Nat) : Regs :=
  { r with
    cf := 0
    of_ := 0
    sf := Binary.INT_SLESS.eval 1 a 0
    zf := Binary.INT_EQUAL.eval 1 b 0
    pf := Binary.INT_EQUAL.eval 1 (Unary.POPCOUNT.eval 1 1 (c &&& 255) &&& 1) 0 }

private theorem computed_eq (r : Regs) (v : Nat) (hv : v < 128) :
    computed r v v v = flags r v := by
  have b : 2 * (BitVec.ofNat 8 v).toNat < 2^8 := by simp; omega
  have sf : Binary.INT_SLESS.eval 1 v 0 = 0 := by
    simp [Binary.eval, BitVec.toInt_eq_toNat_of_lt b]
    omega
  have byte : v &&& 255 = v := (Nat.and_two_pow_sub_one_eq_mod v 8).trans (by omega)
  have parity (x : Nat) : x &&& 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1
  simp only [computed, flags, sf, byte, parity]
  rfl

-- Kernel reduction isolates the data operations of both concrete packets.
-- Keep the three loaded operands separate until read stability is proved.
private def actions (extra : Bool) (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    Except Fault Flow := do
  let addr := address r
  let (v, s) ← load l s addr
  let masked := v &&& 127
  let s ← store l s addr 1 masked
  if extra then
    let (a, s) ← load l s addr
    let (b, s) ← load l s addr
    let (c, s) ← load l s addr
    return .next (pc + 5) (computed r a b c) s
  else
    return .next (pc + 5) (computed r masked masked masked) s

private theorem actions_eq (extra : Bool) (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    actions extra pc l r s = maskOutcome extra pc l r s := by
  let a := address r
  cases loc : region l s .load a 1 with
  | error e =>
    simp only [actions, maskOutcome, load, ← show a = address r from rfl, loc, bind, Except.bind]
  | ok tag =>
    cases cell : s.bytes[a - s.base]?.join with
    | none =>
      simp only [actions, maskOutcome, load, ← show a = address r from rfl, loc, cell, bind, Except.bind]
      rfl
    | some b =>
      let v := b.toNat &&& 127
      have small : v < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have rem : v % 256 = v := by omega
      let first : State := { s with events := s.events.push ⟨.load, tag, a, 1, b.toNat⟩ }
      let second : State := { first with
        bytes := s.bytes.setIfInBounds (a - s.base) (some v.toUInt8)
        events := first.events.push ⟨.store, tag, a, 1, v⟩ }
      have read : load l s a = .ok (b.toNat, first) := by
        simp only [load, loc, bind, Except.bind, cell]
        rfl
      have tag' := region_same loc first .store rfl rfl
      have write : store l first a 1 v = .ok second := by
        simp [store, tag', rem, bind, Except.bind, pure, Except.pure, second, first]
      obtain ⟨_, ht, again⟩ := store_read write
      rw [tag'] at ht
      cases ht
      rw [rem] at again
      let nextLog := fun (log : Array Event) => log.push ⟨.load, tag, a, 1, v⟩
      let t (log : Array Event) := { second with events := log }
      have loads (log : Array Event) : load l (t log) a = .ok (v, t (nextLog log)) := again log
      have initial : load l second a = .ok (v, t (nextLog second.events)) := loads _
      cases extra <;>
        simp only [actions, maskOutcome, ← show a = address r from rfl, loc, cell, read,
          ← show v = b.toNat &&& 127 from rfl, write, initial, loads, bind, Except.bind,
          Bool.false_eq_true, ↓reduceIte, computed_eq r v small]
      all_goals
        simp only [t, nextLog, second, first, maskEvents, Bool.false_eq_true, ↓reduceIte,
          Array.push_eq_append, Array.append_assoc]
        rfl

public theorem raw_eq (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    (rawMask pc).step l r s = maskOutcome true pc l r s :=
  actions_eq true pc l r s

public theorem saved_eq (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    (savedMask pc).step l r s = maskOutcome false pc l r s :=
  actions_eq false pc l r s

public theorem address_eq {l : Layout} {r : Regs} (valid : l.valid = true) (stack : r.rsp = l.rsp) :
    address r = l.scratch := by
  simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  unfold address modulus Layout.scratch
  omega

public theorem mask_step (pc : Nat) (l : Layout) (r : Regs) (s : State) (log : Array Event) :
    ((savedMask pc).step l r { s with events := log }).map unpack =
      (((rawMask pc).step l r s).map unpack).map
        (fun t => (t.1, update true s.events.size log t.2)) := by
  rw [saved_eq, raw_eq]
  have same : region l { s with events := log } .load (address r) 1 =
      region l s .load (address r) 1 := rfl
  simp only [maskOutcome, same]
  cases region l s .load (address r) 1 with
  | error e => rfl
  | ok tag =>
    simp only [bind, Except.bind]
    cases s.bytes[address r - s.base]?.join with
    | none => rfl
    | some b =>
      simp [pure, Except.pure, Except.map, unpack, update, withLog, keep, Array.extract_append,
        maskEvents]

public theorem raw_ne_saved (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    (rawMask pc).step l r s ≠ (savedMask pc).step l r s ↔
      ∃ out, (savedMask pc).step l r s = .ok out := by
  rw [raw_eq, saved_eq]
  simp only [maskOutcome]
  cases region l s .load (address r) 1 with
  | error _ => simp [bind, Except.bind]
  | ok tag =>
    simp only [bind, Except.bind]
    cases s.bytes[address r - s.base]?.join with
    | none => simp
    | some b =>
      constructor
      · intro _; exact ⟨_, rfl⟩
      · intro _ h
        have sizes := congrArg (fun out => out.map (fun f => (unpack f).2.2.events.size)) h
        simp [pure, Except.pure, Except.map, unpack, maskEvents] at sizes

public theorem replace_iff (bytes : List UInt8) (i j : Instr) :
    replace? bytes i = some j ↔ bytes = maskBytes ∧ i = rawMask i.pc ∧ j = savedMask i.pc := by
  simp [replace?, and_assoc, eq_comm]

end Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs
