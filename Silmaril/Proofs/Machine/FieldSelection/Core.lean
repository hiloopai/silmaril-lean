module

public import Silmaril.Machine.FieldSelection.Defs
import Silmaril.Machine.Memory.Agrees.Thms

public section
namespace Silmaril.Proofs.Machine.FieldSelection
open Silmaril.Machine Silmaril.Machine.FieldSelection

theorem loadSI_eq (m : Memory) (p : Ptr) (off : Nat) : loadSI m p off = field m p off := by
  unfold loadSI field
  by_cases h : (span (p.toNat + off)).Fits (2^64)
  · simp only [h, ↓reduceIte]
    change p.toNat + off + 4 ≤ 2^64 at h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
      Nat.mod_eq_of_lt (show p.toNat + off < 2^64 by omega)]
  · simp only [h, ↓reduceIte]

theorem diamond_run {A B : Type} (p : Ptr) (arm : Bool → Option A) (merge : Bool → A → B)
    (fuel : Nat) :
    (diamond p arm merge).run fuel .entry =
      if 3 ≤ fuel then (arm (decide (p = 0))).map (merge (decide (p = 0))) else none := by
  rcases fuel with _ | _ | _ | n
  · rfl
  · rfl
  · simp only [SSA.ControlFlow.Driver.run, diamond]
    cases arm (decide (p = 0)) <;> rfl
  · simp only [SSA.ControlFlow.Driver.run, diamond]
    cases arm (decide (p = 0)) <;> rfl

private theorem read32_iff (m : Memory) (a : Nat) (o : Observation) :
    read32 m a = some o ↔ o.read = some (span a) ∧
      ∀ j < 4, m.readByte? (a + j) = some ((PackedNat.ofBitVec o.value).getByte j) := by
  have bytes := (m.readPacked?_eq_some_iff (span a) (PackedNat.ofBitVec o.value)).trans
    (m.agrees_iff (span a) (PackedNat.ofBitVec o.value))
  change _ ↔ ∀ j < 4,
    m.readByte? (a + j) = some ((PackedNat.ofBitVec o.value).getByte j) at bytes
  rw [← bytes, read32, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, h, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨h, hv⟩
    exact ⟨_, hv, by cases o; cases h; rfl⟩

theorem run_iff (g : Getter) (i : Input) (fuel : Nat) (o : Observation) :
    g.run i fuel = some o ↔ 3 ≤ fuel ∧ g.Produces i o := by
  by_cases n : 3 ≤ fuel
  · by_cases hp : i.di g.base = 0#64
    · simp [Getter.run, diamond_run, Getter.arm, Getter.Produces, n, hp, eq_comm]
    · by_cases fit : (span ((i.di g.base).toNat + g.offset)).Fits (2^64) <;>
        simp [Getter.run, diamond_run, Getter.arm, Getter.Produces, n, hp, field, fit, read32_iff]
  · simp [Getter.run, diamond_run, n]

theorem frame (g : Getter) (i : Input) (m : Memory) (fuel : Nat)
    (h : i.di g.base ≠ 0 → ∀ j < 4,
      m.readByte? ((i.di g.base).toNat + g.offset + j) =
        i.mem.readByte? ((i.di g.base).toNat + g.offset + j)) :
    g.run { i with mem := m } fuel = g.run i fuel := by
  by_cases hp : i.di g.base = 0#64
  · simp [Getter.run, diamond_run, Getter.arm, hp]
  · let s := span ((i.di g.base).toNat + g.offset)
    have same := (Memory.readPacked?_eq_iff (s := s)).mpr (h hp) s ⟨le_rfl, le_rfl⟩
    unfold s at same
    simp only [Getter.run, diamond_run, Getter.arm, field, read32, same]

theorem read32_present (m : Memory) (a : Nat) :
    read32 m a ≠ none ↔ ∀ j < 4, m.readByte? (a + j) ≠ none := by
  simp only [read32, ne_eq, Option.map_eq_none_iff]
  rw [m.readPacked?_eq_none_iff_hole (span a)]
  simp [span]

theorem readable_iff (g : Getter) (i : Input) (n : Nat) :
    g.run i n ≠ none ↔ 3 ≤ n ∧ g.Readable i := by
  by_cases hn : 3 ≤ n
  · by_cases hp : i.di g.base = 0#64
    · simp [Getter.run, diamond_run, Getter.arm, Getter.Readable, hp, hn]
    · by_cases fit : (span ((i.di g.base).toNat + g.offset)).Fits (2^64) <;>
        simp [Getter.run, diamond_run, Getter.arm, Getter.Readable, hp, hn, field, fit,
          read32_present]
  · simp [Getter.run, diamond_run, hn]

theorem decode_sound {A B : Type} [Lean.FromJson B] [Lean.ToJson B]
    {recover : B → Option A} {j : Lean.Json} {t : B} {r : A}
    (h : decode recover j = some (t, r)) : recover t = some r := by
  simp only [decode, Option.bind_eq_some_iff] at h
  obtain ⟨b, _, h⟩ := h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨a, ha, rfl, rfl⟩ := h
    exact ha
  · contradiction

end Silmaril.Proofs.Machine.FieldSelection
