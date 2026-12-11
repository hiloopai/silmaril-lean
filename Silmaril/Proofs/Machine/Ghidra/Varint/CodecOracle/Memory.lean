module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Paths

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs

open Codec (State)

@[expose] public def readAt (s : State) (p v : Nat) : State :=
  { s with events := s.events.push ⟨.load, .buffer, p, 1, v⟩ }

@[expose] public def written (s : State) (p n v : Nat) : State :=
  { s with bytes := write s (scatter .write p n v)
           events := s.events.push ⟨.store, if n = 1 then .buffer else .result, p, n, v⟩ }

private theorem region (s : State) (p n : Nat) (k : Codec.Kind)
    (h : Backing s) (hp : (p = 16 ∨ p = 17) ∧ n = 1 ∨ p = 32 ∧ n = 8) :
    Codec.region layout s k p n = .ok (if n = 1 then .buffer else .result) := by
  have bound : p + n ≤ s.bytes.size := by have := h.2.1; omega
  simp only [Codec.region, h.1, Nat.zero_add, Nat.zero_le, bound]
  rcases hp with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

public theorem read_eq (s : State) (p : Nat) (a : UInt8) (h : Backing s)
    (hp : p = 16 ∨ p = 17) (ha : s.bytes[p]? = some (some a)) :
    transfer s [⟨.read, p, a.toNat⟩] = some (readAt s p a.toNat) ∧
    Codec.load layout s p = .ok (a.toNat, readAt s p a.toNat) := by
  constructor
  · simp [transfer, hp, readAt, ha, show a.toNat < 256 from a.toNat_lt]
  · simp [Codec.load, region s p 1 .load h (.inl ⟨hp, rfl⟩), h.1, ha, readAt]
    rfl

public theorem scatter_byte (p v : Nat) (hv : v < 256) :
    scatter .write p 1 v = [⟨.write, p, v⟩] := by
  simp [scatter, Nat.mod_eq_of_lt hv]

private theorem store_eq (s : State) (p n v : Nat) (h : Backing s)
    (hp : (p = 16 ∨ p = 17) ∧ n = 1 ∨ p = 32 ∧ n = 8) (hv : v < 256^n) :
    Codec.store layout s p n v = .ok (written s p n v) := by
  have width : (n == 1 || n == 8) = true := by simp; omega
  simp only [Codec.store, width, ↓reduceIte, region s p n .store h hp, h.1, Nat.sub_zero,
    bind, Except.bind, pure, Except.pure, Nat.mod_eq_of_lt hv, written, write, scatter,
    List.foldl_map]
  have mod (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x := by
    apply UInt8.toNat_inj.mp
    simp
  simp [mod]

public theorem byte_eq (s : State) (p v : Nat) (h : Backing s)
    (hp : p = 16 ∨ p = 17) (hv : v < 256) :
    transfer s [⟨.write, p, v⟩] = some (written s p 1 v) ∧
    Codec.store layout s p 1 v = .ok (written s p 1 v) := by
  refine ⟨?_, store_eq s p 1 v h (.inl ⟨hp, rfl⟩) hv⟩
  have bound : p + 1 ≤ s.bytes.size := by have := h.2.1; omega
  simp [transfer, little, scatter_byte p v hv, hp, bound, written]

public theorem word_eq (s : State) (v : Nat) (h : Backing s) (hv : v < 16384) :
    transfer s (scatter .write 32 8 v) = some (written s 32 8 v) ∧
    Codec.store layout s 32 8 v = .ok (written s 32 8 v) := by
  refine ⟨?_, store_eq s 32 8 v h (.inr ⟨rfl, rfl⟩) (by omega)⟩
  have bound : 40 ≤ s.bytes.size := by have := h.2.1; omega
  have eq : v % 256 + 256 * (v / 256) = v := by omega
  simp [word v hv, wordBytes, transfer, written, little, eq, bound]

public theorem unchanged (g : List Byte) (s : State) (i : Nat)
    (h : ∀ b ∈ g, b.addr ≠ i) :
    (write s g).size = s.bytes.size ∧ (write s g)[i]? = s.bytes[i]? := by
  induction g generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons b rest ih =>
    let t := { s with bytes := s.bytes.setIfInBounds b.addr (some b.value.toUInt8) }
    have hr := ih t (fun a ha => h a (.tail b ha))
    change (write t rest).size = _ ∧ (write t rest)[i]? = _
    simpa [t, h b (.head rest)] using hr

public theorem written_backing (s : State) (p n v : Nat) (h : Backing s)
    (hp : p + n ≤ 40) : Backing (written s p n v) := by
  have same (i : Nat) := unchanged (scatter .write p n v) s (72+i) (by
    intro b hb
    simp only [scatter, List.mem_map, List.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    change p + j ≠ 72+i
    omega)
  refine ⟨h.1, ?_, ?_⟩
  · simpa [written, (same 0).1] using h.2.1
  · simpa only [linked, written, (same _).2] using h.2.2

end Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs
