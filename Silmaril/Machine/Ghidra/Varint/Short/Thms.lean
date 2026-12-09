module

public import Silmaril.Machine.Ghidra.Varint.Short.Defs
public import Silmaril.Machine.Ghidra.Varint.Codec.Thms
public import Silmaril.Machine.Ghidra.Varint.Codec.Expected
public import Silmaril.Machine.Ghidra.Varint.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Put
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Expected
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Roundtrip

/-! Raw p-code execution on the pinned SQLite snapshot. Success observes the
entire caller state, including the event prefix. Failure observes the first
diagnostic. -/

public section

namespace Silmaril.Machine.Ghidra.Varint.Short

open Codec (State Layout)

/-- All public short puts, including failures at either store. -/
theorem put_eq (x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384) :
    Codec.runPut x s l = putSpec x s l :=
  Proofs.invoke_put x s l hx Codec.budget (by decide)

/-- Decode the full lift before execution. Fuel counts instruction markers. -/
theorem checked_put (x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384)
    (fuel : Nat) (enough : 12 ≤ fuel) :
    Codec.invokeChecked Codec.code .put l x s fuel = putSpec x s l := by
  rw [Codec.invokeChecked_code]
  exact Proofs.invoke_put x s l hx fuel enough

/-- Agreement with the independent wire, event and memory specification. -/
theorem put_expected (x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384) :
    Codec.runPut x s l = Codec.Expected.put false l x s :=
  (put_eq x s l hx).trans (Proofs.expected_put x s l hx).symm

/-- On short words the canonical wire length is the measured seven-bit group count. -/
theorem width_eq_measured (x : UInt64) (hx : x.toNat < 16384) : width x = measured x := by
  by_cases h : x.toNat < 128 <;> simp [measured, groups, width, h, show x.toNat / 128 < 128 by omega]

/-- Backing for just the encoded bytes suffices, with no initialization required. -/
theorem put_ok (x : UInt64) (s : State) (l : Layout)
    (hx : x.toNat < 16384) (hl : l.valid) (hb : backed s l.buffer (width x).toNat) :
    ∃ t, Codec.runPut x s l = .ok (width x, t) ∧ shortInput t l := by
  rw [put_eq x s l hx]
  exact Proofs.put_ok x s l hx hl hb

end Silmaril.Machine.Ghidra.Varint.Short
