module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.PossibleString.PackedSlice.Thms

@[expose] public section
namespace Silmaril.Machine

open Silmaril Silmaril.PossibleString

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

@[simp] theorem Memory.Uninit.freeze_point' (u : Memory.Uninit) :
    u.freeze.point = u.point := rfl

theorem Memory.Uninit.ext {u v : Memory.Uninit} (h : u.freeze = v.freeze) : u = v := by
  rcases u with ⟨nu, hu⟩
  rcases v with ⟨nv, hv⟩
  have hp := congrArg Memory.Nondet.point h
  change nu = nv at hp
  subst nv
  rfl

end Silmaril.Machine
