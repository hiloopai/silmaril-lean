module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Thms

/-! # Replay of bulk calls with the original Sail SC handler -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC.Proofs

open Silmaril.X86.MemoryModel.Tso V2.X86 V2.X86.Bridge

variable {T : Type}

private theorem write_one (h : Mem) (a : Nat) (b : Byte) :
    writeMem h a [b] = put h a (some b) := by
  funext x
  by_cases e : x = a
  · simp [writeMem, entryByte, put, e]
  · by_cases l : a ≤ x
    · have z : 1 ≤ x - a := by omega
      have off : [b][x-a]? = none := List.getElem?_eq_none z
      simp [writeMem, entryByte, put, l, e, off]
    · simp [writeMem, entryByte, put, l, e]

private theorem load (t : T) (h : Mem) (a : Nat) (b : Byte)
    (bound : a < 2^64) (atByte : h a = some b) :
    Control.sc t (.read 1 0 ⟨readAcc, BitVec.ofNat 64 a, ()⟩)
      (.ok ⟨fun _ => UInt8.ofBitVec b, Fin.elim0⟩) (.load t a [b]) h h := by
  let req : MemRequest 1 0 64 Unit X86AccessDescriptor := ⟨readAcc, BitVec.ofNat 64 a, ()⟩
  let r : ReadResult 1 0 := ⟨fun _ => UInt8.ofBitVec b, Fin.elim0⟩
  have addr : req.address.toNat = a := Nat.mod_eq_of_lt bound
  have bytes : readResultToBytes 1 r = [b] := by simp [readResultToBytes, r]
  refine ⟨?_, rfl, rfl, ?_⟩
  · have obs := Control.Observes.load (t := t) 1 req rfl r
    rwa [addr, bytes] at obs
  · change readMem h req.address.toNat 1 = some (readResultToBytes 1 r)
    simp [addr, bytes, readMem, atByte]

private theorem store (t : T) (h : Mem) (a : Nat) (b : Byte)
    (bound : a < 2^64) :
    Control.sc t (.write 1 0 ⟨writeAcc, BitVec.ofNat 64 a, ()⟩
      (fun _ => UInt8.ofBitVec b) Fin.elim0) (.ok ()) (.store t a [b]) h (put h a (some b)) := by
  let req : MemRequest 1 0 64 Unit X86AccessDescriptor := ⟨writeAcc, BitVec.ofNat 64 a, ()⟩
  let data : Fin 1 → UInt8 := fun _ => UInt8.ofBitVec b
  have addr : req.address.toNat = a := Nat.mod_eq_of_lt bound
  have bytes : dataToBytes 1 data = [b] := by simp [dataToBytes, data]
  refine ⟨?_, rfl, rfl, ?_⟩
  · have obs := Control.Observes.store (t := t) 1 req rfl data Fin.elim0
    rwa [addr, bytes] at obs
  · change put h a (some b) = writeMem h req.address.toNat (dataToBytes 1 data)
    rw [addr, bytes, write_one]

theorem realizes (t : T) (c : Call) (p : Policy) (h : Mem)
    (guard : Allowed (checked p h) c) :
    execution t c h (paint (c.op.input some) c.dst 0 c.count h) := by
  rcases c with ⟨d, op, n⟩
  apply replay (op.input some) d 0 n h id
  intro i _ hi u _ intact
  have db : d+i < 2^64 := by
    have b := ((valid_iff ..).mp guard.dst).2.1
    simp only [checked] at b
    omega
  have src : ∀ x, op.source = some x → x+i < 2^64 ∧ ∃ b, h (x+i) = some b := by
    intro x hx
    obtain ⟨_, b, r⟩ := (valid_iff ..).mp (guard.src x hx)
    simp only [checked] at b r
    refine ⟨by omega, ?_⟩
    have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp r).2 i (List.mem_range.mpr (by omega))
    exact Option.isSome_iff_exists.mp a
  cases op with
  | memset v => exact ⟨_, rfl, store t u (d+i) (BitVec.ofInt 8 v) db⟩
  | memcpy x | memmove x =>
    obtain ⟨xb, b, hb⟩ := src x rfl
    change u (x+i) = h (x+i) at intact
    change iteration t d _ i u (put u (d+i) (u (x+i)))
    rw [intact, hb]
    exact ⟨b, load t u (x+i) b xb (intact.trans hb), store t u (d+i) b db⟩

private theorem unique (t : T) (c : Call) (h u v : Mem)
    (hu : execution t c h u) (hv : execution t c h v) : u = v := by
  let step := iteration t c.dst c.op
  have det : ∀ i h u v, step i h u → step i h v → u = v := by
    rintro i m s s' ⟨b, r, w⟩ ⟨b', r', w'⟩
    have eq : b = b' := by
      cases hs : c.op.source <;> simp only [hs] at r r'
      · exact Option.some.inj (r.symm.trans r')
      · have bytes := r.2.2.2.symm.trans r'.2.2.2
        simpa [readResultToBytes] using bytes
    subst b'
    exact w.2.2.2.trans w'.2.2.2.symm
  let back := (c.op.input some).backward c.dst
  suffices ∀ n k u v, Chain step back k n h u → Chain step back k n h v → u = v from
    this _ _ _ _ hu hv
  intro n
  induction n with
  | zero => exact fun _ _ _ a b => a.symm.trans b
  | succ n ih =>
    rintro k s s' ⟨m, a, w⟩ ⟨m', a', w'⟩
    cases ih _ _ _ a a'
    exact det _ _ _ _ w w'

theorem execution_iff (policy : T → Mem → Policy) (t : T) (c : Call) (h u : Mem)
    (guard : Allowed (checked (policy t h) h) c) :
    execution t c h u ↔ (port policy).spec t c h = some (.ok c.dst, u) := by
  rw [spec_ok]
  have run := realizes t c (policy t h) h guard
  constructor
  · intro r; exact ⟨guard, rfl, unique t c h _ _ r run⟩
  · rintro ⟨_, _, rfl⟩; exact run

theorem locked_replay [DecidableEq T] (key : Nat) (policy : T → Joint T → Policy)
    (t : T) (c : Call) (s u : Joint T)
    (ok : (lockedPort key policy).spec t c s = some (.ok c.dst, u)) :
    s.2.owner key = some t ∧ u.2 = s.2 ∧ execution t c s.1 u.1 := by
  obtain ⟨guard, _, rfl⟩ := (spec_ok ..).mp ok
  have owner := guard.access
  simp only [lockedPort, checked] at owner
  split at owner
  · exact ⟨by assumption, rfl, realizes t c _ s.1 guard⟩
  · contradiction

private theorem narrow (lo hi x n i : Nat) (ordinary : Nat → Bool)
    (h u : Mem) (intact : u (x+i) = h (x+i)) (lt : i < n)
    (valid : let a := checked (privateRegion lo hi ordinary) h
      a.valid a.readable x n = true) :
    let a := checked (privateRegion lo hi ordinary) u
    a.valid a.readable (x+i) 1 = true := by
  simp [valid_iff, checked, privateRegion, mapped, List.all_eq_true] at valid ⊢
  grind

theorem region_pieces (lo hi : Nat) (ordinary : Nat → Bool)
    (t : T) (d x n : Nat) (h u : Mem) :
    let p := port (fun (_ : T) _ => privateRegion lo hi ordinary)
    p.spec t ⟨d, .memmove x, n⟩ h = some (.ok d, u) → Pieces p t d x n h u := by
  intro p ok
  obtain ⟨g, _, _⟩ := (spec_ok ..).mp ok
  apply move_via_copies _ _ _ _ _ _ _ ok
  intro i lt v di xi
  refine ⟨narrow lo hi d n i ordinary h v di lt g.dst,
    narrow lo hi x n i ordinary h v xi lt (g.src x rfl), ?_⟩
  have both := g.access
  simp [p, port, checked, privateRegion, Op.source, List.all_eq_true] at both ⊢
  grind

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC.Proofs
