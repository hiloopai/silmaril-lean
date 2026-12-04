module

public import Silmaril.Prelude.PossibleString.Defs
public import Silmaril.Prelude.PossibleString.PackedSlice.Defs

@[expose] public section
namespace Silmaril.Machine

open Silmaril Silmaril.PossibleString

/-- Raw packed-span observations. -/
structure Memory.Extension where
  Agrees : (s : Span.Absolute) → PackedNat (8 * s.length) → Prop

/-- A packed-span relation with an exact independent-byte point. -/
structure Memory.Nondet extends Memory.Extension where
  point : BytePoint
  coherent : ∀ (s : Span.Absolute) (v : PackedNat (8 * s.length)),
    toExtension.Agrees s v ↔ PackedSlice.Agrees point s v

def Memory.CellOK (s : Set UInt8) : Prop := s.Subsingleton ∨ s = Set.univ

noncomputable def Memory.normalizeCell (s : Set UInt8) : Set UInt8 := by
  classical
  exact if s.Subsingleton then s else Set.univ

structure Memory.Uninit where
  point : BytePoint
  fiber_kind : ∀ address, Memory.CellOK (point address)

noncomputable def Memory.Uninit.freeze (u : Memory.Uninit) : Memory.Nondet :=
  ⟨⟨fun s v => PackedSlice.Agrees u.point s v⟩, u.point, fun _ _ => Iff.rfl⟩

noncomputable def Memory.Nondet.toUninit (n : Memory.Nondet) : Memory.Uninit where
  point := fun address => Memory.normalizeCell (n.point address)
  fiber_kind := by
    intro address
    by_cases h : (n.point address).Subsingleton
    · exact Or.inl (by simp [Memory.normalizeCell, h])
    · exact Or.inr (by simp [Memory.normalizeCell, h])

@[simp] theorem Memory.Uninit.freeze_point (u : Memory.Uninit) :
    u.freeze.point = u.point := rfl

@[simp] theorem Memory.Nondet.toUninit_point (n : Memory.Nondet) (address : Nat) :
    n.toUninit.point address = Memory.normalizeCell (n.point address) := rfl

/-- A deterministic partial byte memory with a certified executable reader. -/
structure Memory extends Memory.Nondet where
  readByte? : Nat → Option UInt8
  readByte?_iff : ∀ (address : Nat) (byte : UInt8),
    readByte? address = some byte ↔ byte ∈ toNondet.point address
  deterministic : ∀ address, (toNondet.point address).Subsingleton

@[simp] theorem Memory.coherent_iff (m : Memory) (s : Span.Absolute)
    (v : PackedNat (8 * s.length)) :
    m.toExtension.Agrees s v ↔ PackedSlice.Agrees m.point s v :=
  m.toNondet.coherent s v

/-- The memory whose byte at each address is given by a partial reader. -/
def Memory.ofReader (read : Nat → Option UInt8) : Memory where
  toNondet := Nondet.mk
    ⟨fun s v => PackedSlice.Agrees (fun address =>
      match read address with
      | none => ∅
      | some byte => {byte}) s v⟩
    (fun address => match read address with
      | none => ∅
      | some byte => {byte})
    (fun _ _ => Iff.rfl)
  readByte? := read
  readByte?_iff := by
    intro address byte
    cases h : read address with
    | none => simp [h]
    | some value => simp [h, eq_comm]
  deterministic := by
    intro address
    cases h : read address with
    | none => simp [h]
    | some value => simp [h]

noncomputable def Memory.determinize (p : Silmaril.PossibleString.Point UInt8) : Memory := by
  exact Memory.ofReader (Silmaril.PossibleString.Point.determinizeReader p)

noncomputable def Memory.ofPoint (p : Silmaril.PossibleString.Point UInt8)
    (_hp : Silmaril.PossibleString.Deterministic p) : Memory :=
  Memory.determinize p

noncomputable def Memory.ofPossible (p : Silmaril.PossibleString.Point UInt8)
    (hp : Silmaril.PossibleString.Deterministic p) : Memory :=
  Memory.ofPoint p hp

@[simp] theorem Memory.readByte?_ofReader (read : Nat → Option UInt8) (address : Nat) :
    (Memory.ofReader read).readByte? address = read address := rfl

@[simp] theorem Memory.point_ofReader (read : Nat → Option UInt8) :
    (Memory.ofReader read).point = fun address => match read address with
      | none => ∅
      | some byte => {byte} := rfl

/-- Addresses with an executable byte. This is actual support, not a declared range bound. -/
def Memory.footprint (m : Memory) : Set Nat := Silmaril.PossibleString.support m.point

@[simp] theorem Memory.mem_footprint (m : Memory) (address : Nat) :
    address ∈ m.footprint ↔ (m.readByte? address).isSome := by
  change (m.point address).Nonempty ↔ (m.readByte? address).isSome
  cases h : m.readByte? address with
  | none =>
    constructor
    · intro hm
      obtain ⟨byte, hb⟩ := hm
      have heq := (m.readByte?_iff address byte).mpr hb
      simp [h] at heq
    · intro hm
      simp at hm
  | some byte =>
    constructor
    · intro _
      simp
    · intro _
      exact ⟨byte, (m.readByte?_iff address byte).mp (by simp [h])⟩

@[simp] theorem Memory.point_none (m : Memory) (address : Nat)
    (h : m.readByte? address = none) : m.point address = ∅ := by
  apply Set.ext
  intro byte
  constructor
  · intro hb
    have heq := (m.readByte?_iff address byte).mpr hb
    simp [h] at heq
  · intro hb
    simp at hb

@[simp] theorem Memory.point_some (m : Memory) (address : Nat) (byte : UInt8)
    (h : m.readByte? address = some byte) : m.point address = {byte} := by
  apply Set.ext
  intro value
  constructor
  · intro hv
    have hr : m.readByte? address = some value := (m.readByte?_iff address value).mpr hv
    rw [h] at hr
    exact Set.mem_singleton_iff.mpr (Option.some.inj hr.symm)
  · intro hv
    have e : value = byte := Set.mem_singleton_iff.mp hv
    apply (m.readByte?_iff address value).mp
    rw [e]
    exact h

theorem Memory.deterministic_point (m : Memory) :
    Silmaril.PossibleString.Deterministic m.point := m.deterministic

theorem Memory.point_of_some (m : Memory) (address : Nat) (byte : UInt8)
    (h : m.readByte? address = some byte) : byte ∈ m.point address :=
  (m.readByte?_iff address byte).mp h

theorem Memory.ext_readByte? {m m' : Memory}
    (h : ∀ address, m.readByte? address = m'.readByte? address) : m = m' := by
  have hp : m.point = m'.point := by
    funext address
    apply Set.ext
    intro byte
    constructor
    · intro hb
      apply (m'.readByte?_iff address byte).mp
      rw [← h address]
      exact (m.readByte?_iff address byte).mpr hb
    · intro hb
      apply (m.readByte?_iff address byte).mp
      rw [h address]
      exact (m'.readByte?_iff address byte).mpr hb
  cases m with
  | mk n r cert det =>
    cases m' with
    | mk n' r' cert' det' =>
      cases n with
      | mk e p law =>
        cases n' with
        | mk e' p' law' =>
          simp only at hp h ⊢
          have hpEq : p = p' := hp
          cases hpEq
          have he : e = e' := by
            cases e with
            | mk rel =>
              cases e' with
              | mk rel' =>
                congr
                funext s v
                exact propext (law s v |>.trans (law' s v).symm)
          cases he
          have hr : r = r' := funext h
          cases hr
          rfl

/-- The point field is the semantic reader view. -/
abbrev Memory.toPossible (m : Memory) : Silmaril.PossibleString.Point UInt8 := m.point


end Silmaril.Machine
