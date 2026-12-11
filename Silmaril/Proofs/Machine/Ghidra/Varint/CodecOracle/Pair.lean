module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Defs
import Silmaril.Machine.Ghidra.Varint.Short.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle.Calls

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs

open Codec (State)
open Monotonicity

set_option maxRecDepth 4096 in
public theorem inhabited : ready witness layout :=
  ⟨rfl, ⟨rfl, by decide, by decide⟩, .two 128 0 (by decide) (by decide) (by decide) (by decide)⟩

public theorem roundtrip (x : UInt64) (hx : x.toNat < 16384) (s : State) (h : Backing s) :
    ∃ u, (∀ y, runs oracle (pair x) s layout y ↔ y = .ok ([measured x, measured x], u)) ∧
      u.events.back? = some ⟨.store, .result, 32, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → Short.byteAt? u (32 + i) = some (x.toNat / 256^i).toUInt8 := by
  have size := h.2.1
  have hb : Short.backed s 16 (Short.width x).toNat := by
    unfold Short.backed Short.width
    split <;> simp [h.1] <;> omega
  have hr : Short.backed s 32 8 := by simp [Short.backed, h.1]; omega
  obtain ⟨t, u, put, valid, get, event, bytes⟩ := Short.roundtrip x s layout hx (by decide) hb hr
  rw [Short.put_eq x s layout hx] at put
  rw [Short.get_eq t layout valid] at get
  obtain ⟨n, a, p, pe, ha, ca⟩ := calls h (.put hx)
  change Short.putSpec x s layout = _ at pe
  rw [put] at pe
  cases pe
  obtain ⟨m, b, g, ge, _⟩ := calls ha ca
  change Short.getSpec _ layout = _ at ge
  rw [get] at ge
  cases ge
  refine ⟨_, ?_, event, bytes⟩
  simp [pair, runs, sequence, oracle, p, g, Except.map, and_assoc]

public theorem strict :
    let p := runs oracle (pair 128)
    let q := runs oracle (.choice (pair 128) (pair 129))
    RefinesOn ready p q ∧ ¬ RefinesOn ready q p := by
  refine ⟨fun _ _ _ _ h => .inl h, fun rev => ?_⟩
  obtain ⟨t, a, ea, _⟩ := roundtrip 128 (by decide) witness inhabited.2.1
  obtain ⟨u, b, eb, _⟩ := roundtrip 129 (by decide) witness inhabited.2.1
  have eq := (a _).mp (rev _ _ inhabited _ (.inr ((b _).mpr rfl)))
  have same := congrArg Prod.snd (Except.ok.inj eq)
  change u = t at same
  rw [same, ea] at eb
  contradiction

end Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs
