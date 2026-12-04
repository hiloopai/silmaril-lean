module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.PossibleString.PackedSlice.Thms
import Silmaril.Proofs.Machine.Memory.Laws

@[expose] public section
namespace Silmaril.Machine

open Silmaril Silmaril.PossibleString

theorem Memory.determinize_apply_of_eq_singleton {p : Point UInt8} {address : Nat}
    {byte : UInt8} (h : p address = {byte}) :
    (Memory.determinize p).readByte? address = some byte :=
  Proofs.Machine.Memory.determinize_apply_of_eq_singleton h

theorem Memory.determinize_apply_eq_some_iff {p : Point UInt8} {address : Nat} {byte : UInt8} :
    (Memory.determinize p).readByte? address = some byte ↔ p address = {byte} :=
  Proofs.Machine.Memory.determinize_apply_eq_some_iff

theorem Memory.determinize_apply_eq_none_iff {p : Point UInt8} {address : Nat} :
    (Memory.determinize p).readByte? address = none ↔ ¬ ∃ byte, p address = {byte} :=
  Proofs.Machine.Memory.determinize_apply_eq_none_iff

theorem Memory.determinize_apply_of_not_subsingleton {p : Point UInt8} {address : Nat}
    (h : ¬ (p address).Subsingleton) :
    (Memory.determinize p).readByte? address = none :=
  Proofs.Machine.Memory.determinize_apply_of_not_subsingleton h

theorem Memory.determinize_apply_of_eq_empty {p : Point UInt8} {address : Nat}
    (h : p address = ∅) : (Memory.determinize p).readByte? address = none :=
  Proofs.Machine.Memory.determinize_apply_of_eq_empty h

@[simp] theorem Memory.determinize_point (m : Memory) :
    Memory.determinize m.point = m :=
  Proofs.Machine.Memory.determinize_point m

theorem Memory.point_determinize_of_deterministic {p : Point UInt8}
    (hp : Deterministic p) : (Memory.determinize p).point = p :=
  Proofs.Machine.Memory.point_determinize_of_deterministic hp

theorem Memory.ofPoint_eq_determinize (p : Point UInt8)
    (hp : Deterministic p) : Memory.ofPoint p hp = Memory.determinize p := rfl

@[simp] theorem Memory.ofPoint_point (m : Memory) (hp : Deterministic m.point) :
    Memory.ofPoint m.point hp = m :=
  Memory.determinize_point m

@[simp] theorem Memory.point_ofPoint (p : Point UInt8) (hp : Deterministic p) :
    (Memory.ofPoint p hp).point = p :=
  Memory.point_determinize_of_deterministic hp

/-- Reader fields are determined by their certified semantic point. -/
theorem Memory.readByte?_ext {m m' : Memory}
    (hp : ∀ address, m.point address = m'.point address) :
    m.readByte? = m'.readByte? := by
  funext address
  apply Option.ext
  intro byte
  rw [m.readByte?_iff, m'.readByte?_iff, hp address]

/-- Semantic identity is determined by the dependent agreement relation. -/
theorem Memory.ext_agrees {m m' : Memory}
    (h : ∀ s v, m.toExtension.Agrees s v ↔ m'.toExtension.Agrees s v) : m = m' := by
  have hp : ∀ address, m.point address = m'.point address := by
    intro address
    apply Set.ext
    intro byte
    constructor
    · intro hb
      obtain ⟨v, hv, hget⟩ :=
        (PackedSlice.mem_iff_read_one m.point address byte).mp hb
      have hv' := (h ⟨address, 1⟩ v).mp ((m.toNondet.coherent _ _).mpr hv)
      exact (PackedSlice.mem_iff_read_one m'.point address byte).mpr
        ⟨v, (m'.toNondet.coherent _ _).mp hv', hget⟩
    · intro hb
      obtain ⟨v, hv, hget⟩ :=
        (PackedSlice.mem_iff_read_one m'.point address byte).mp hb
      have hv' := (h ⟨address, 1⟩ v).mpr ((m'.toNondet.coherent _ _).mpr hv)
      exact (PackedSlice.mem_iff_read_one m.point address byte).mpr
        ⟨v, (m.toNondet.coherent _ _).mp hv', hget⟩
  have hr := Memory.readByte?_ext hp
  cases m with
  | mk n r cert det =>
    cases m' with
    | mk n' r' cert' det' =>
      cases n with
      | mk e p law =>
        cases n' with
        | mk e' p' law' =>
          simp only at hp hr ⊢
          have hpEq : p = p' := funext hp
          cases hpEq
          have he : e = e' := by
            cases e with
            | mk rel =>
              cases e' with
              | mk rel' =>
                congr
                funext s v
                exact propext (h s v)
          cases he
          cases hr
          rfl

@[simp] theorem Memory.ofReader_readByte? (m : Memory) :
    Memory.ofReader m.readByte? = m := by
  have hp : (Memory.ofReader m.readByte?).point = m.point := by
    apply funext
    intro address
    apply Set.ext
    intro byte
    exact ((Memory.ofReader m.readByte?).readByte?_iff address byte).symm.trans
      (m.readByte?_iff address byte)
  apply Memory.ext_agrees
  intro s v
  rw [Memory.coherent_iff, Memory.coherent_iff, hp]

@[simp] theorem Memory.mem_point_iff_readByte? (m : Memory) (address : Nat) (byte : UInt8) :
    byte ∈ m.point address ↔ m.readByte? address = some byte := by
  exact (m.readByte?_iff address byte).symm

theorem Memory.mem_point_ofReader (read : Nat → Option UInt8) (address : Nat) (byte : UInt8) :
    byte ∈ (Memory.ofReader read).point address ↔ read address = some byte := by
  exact ((Memory.ofReader read).readByte?_iff address byte).symm

theorem Memory.Uninit.ext {u v : Memory.Uninit} (h : u.freeze = v.freeze) : u = v := by
  rcases u with ⟨nu, hu⟩
  rcases v with ⟨nv, hv⟩
  have hp := congrArg Memory.Nondet.point h
  change nu = nv at hp
  subst nv
  rfl

end Silmaril.Machine
