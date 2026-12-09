module

public import Silmaril.Machine.BPF.SpecialMaps.Defs

public section

namespace Silmaril.Proofs.Machine.BPF.SpecialMaps
open Silmaril.Machine.BPF Silmaril.Machine.BPF.SpecialMaps
open Silmaril.Machine.BPF.Maps (Bytes Table Spec)

open Ring

private theorem chain_append (rs : List Record) (a z n : Nat) (h : Chain a rs z) :
    Chain a (rs ++ [⟨z,n,.busy⟩]) (z + extent n) := by
  induction rs generalizing a with
  | nil => change a = z at h; subst a; simp [Chain]
  | cons r rs ih => exact ⟨h.1, ih _ h.2⟩

private theorem chain_le (rs : List Record) (a z : Nat) (h : Chain a rs z) : a ≤ z := by
  induction rs generalizing a with
  | nil => exact Nat.le_of_eq h
  | cons r rs ih => have := ih _ h.2; omega

private theorem chain_map (rs : List Record) (a z : Nat) (f : Record → Record)
    (hf : ∀ r, (f r).ticket = r.ticket ∧ (f r).size = r.size) (h : Chain a rs z) :
    Chain a (rs.map f) z := by
  induction rs generalizing a with
  | nil => exact h
  | cons r rs ih =>
    simp only [List.map_cons, Chain, (hf r).1, (hf r).2]
    exact ⟨h.1, ih _ h.2⟩

theorem ring_empty (side : Producer) (n : Nat) :
    ({ side, capacity := n } : Buffer).Valid := by
  simp [Buffer.Valid, Buffer.used, Chain]

theorem ring_reserve (b b' : Buffer) (n t : Nat) (hb : b.Valid)
    (h : reserve b n = .ok (b',t)) :
    b'.Valid ∧ t = b.producer ∧ b'.used = b.used + extent n ∧ t < b'.producer := by
  have le := chain_le _ _ _ hb.1
  unfold reserve at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      refine ⟨⟨chain_append _ _ _ _ hb.1, ?_⟩, rfl, ?_, ?_⟩
      · change b.producer + extent n - b.consumer ≤ b.limit
        simp only [Buffer.used] at *
        omega
      · simp only [Buffer.used]
        omega
      · simp [extent] <;> omega

theorem ring_commit (b b' : Buffer) (t : Nat) (v : Option Bytes) (f : UInt64)
    (w : Bool) (hb : b.Valid) (h : commit b t v f = .ok (b',w)) :
    b'.Valid ∧ b'.consumer = b.consumer ∧ b'.producer = b.producer ∧
      ∀ r ∈ b'.records, r.ticket = t → r.phase ≠ .busy := by
  simp only [commit] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · cases h
        refine ⟨⟨chain_map _ _ _ _ ?_ hb.1, hb.2⟩, rfl, rfl, ?_⟩
        · intro r
          split <;> simp
        · simp only [List.mem_map]
          rintro r ⟨p, _, rfl⟩
          split <;> cases v <;> simp_all
    · contradiction

theorem ring_busy (b : Buffer) (r : Record) (rs : List Record)
    (h : b.records = r :: rs) (busy : r.phase = .busy) : consume b = none := by
  simp [consume, h, busy]

theorem ring_consume (b b' : Buffer) (v : Option Bytes) (hb : b.Valid)
    (h : consume b = some (b',v)) :
    b'.Valid ∧ b'.used < b.used ∧ b'.producer = b.producer := by
  cases hr : b.records with
  | nil => simp [consume, hr] at h
  | cons r rs =>
    have ch := hb.1
    rw [hr] at ch
    have le := chain_le _ _ _ ch.2
    have pos : 0 < extent r.size := by simp [extent] <;> omega
    have bound := hb.2
    have smaller : b.producer - (b.consumer + extent r.size) < b.used := by
      unfold Buffer.used
      omega
    cases hp : r.phase <;> simp [consume, hr, hp] at h
    all_goals
      obtain ⟨rfl, _⟩ := h
      exact ⟨⟨ch.2, Nat.le_trans (Nat.le_of_lt smaller) bound⟩, smaller, rfl⟩

end Silmaril.Proofs.Machine.BPF.SpecialMaps
