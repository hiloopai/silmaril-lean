module

public import Silmaril.Machine.Ghidra.Varint.Short.Calls
public import Silmaril.Machine.Ghidra.Varint.Codec.Thms
public import Silmaril.Machine.Ghidra.Varint.Codec.Expected
public import Silmaril.Machine.Ghidra.Varint.Thms
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Put
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Get
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Expected
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Roundtrip
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Calls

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

/-- Every get that terminates or faults on reading the first two positions.
The result store may also fault. -/
theorem get_eq (s : State) (l : Layout) (hs : shortInput s l) :
    Codec.runGet s l = getSpec s l :=
  Proofs.invoke_get s l hs Codec.budget (by decide)

/-- Decode the full lift before execution. Fuel counts instruction markers. -/
theorem checked_put (x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384)
    (fuel : Nat) (enough : 12 ≤ fuel) :
    Codec.invokeChecked Codec.code .put l x s fuel = putSpec x s l := by
  rw [Codec.invokeChecked_code]
  exact Proofs.invoke_put x s l hx fuel enough

/-- Sixteen instruction markers suffice even for a noncanonical two-byte input. -/
theorem checked_get (s : State) (l : Layout) (hs : shortInput s l)
    (fuel : Nat) (enough : 16 ≤ fuel) :
    Codec.invokeChecked Codec.code .get l 0 s fuel = getSpec s l := by
  rw [Codec.invokeChecked_code]
  exact Proofs.invoke_get s l hs fuel enough

/-- Agreement with the independent wire, event and memory specification. -/
theorem put_expected (x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384) :
    Codec.runPut x s l = Codec.Expected.put false l x s :=
  (put_eq x s l hx).trans (Proofs.expected_put x s l hx).symm

/-- Agreement with the full codec's independent digit scanner and memory edits. -/
theorem get_expected (s : State) (l : Layout) (hs : shortInput s l) :
    Codec.runGet s l = Codec.Expected.get l s :=
  (get_eq s l hs).trans (Proofs.expected_get s l hs).symm

/-- On short words the canonical wire length is the measured seven-bit group count. -/
theorem width_eq_measured (x : UInt64) (hx : x.toNat < 16384) : width x = measured x := by
  by_cases h : x.toNat < 128 <;> simp [measured, groups, width, h, show x.toNat / 128 < 128 by omega]

/-- Backing for just the encoded bytes suffices, with no initialization required. -/
theorem put_ok (x : UInt64) (s : State) (l : Layout)
    (hx : x.toNat < 16384) (hl : l.valid) (hb : backed s l.buffer (width x).toNat) :
    ∃ t, Codec.runPut x s l = .ok (width x, t) ∧ shortInput t l := by
  rw [put_eq x s l hx]
  exact Proofs.put_ok x s l hx hl hb

/-- A single terminating byte suffices regardless of trailing memory. -/
theorem get_one (s : State) (l : Layout) (a : UInt8)
    (hl : l.valid) (hr : backed s l.result 8)
    (ha : byteAt? s l.buffer = some a) (small : a.toNat < 128) :
    ∃ u, Codec.runGet s l = .ok (1, u) ∧
      u.events.back? = some ⟨.store, .result, l.result, 8, a.toNat⟩ ∧
      ∀ i, i < 8 → byteAt? u (l.result + i) = some (a.toNat / 256^i).toUInt8 := by
  obtain ⟨hs, ok⟩ := Proofs.get_one s l a hl hr ha small
  rw [get_eq s l hs]
  exact ok

/-- The leading digit can be zero (`a = 0x80`). The count still equals two. -/
theorem get_two (s : State) (l : Layout) (a b : UInt8)
    (hl : l.valid) (hr : backed s l.result 8)
    (ha : byteAt? s l.buffer = some a) (large : 128 ≤ a.toNat)
    (hb : byteAt? s (l.buffer + 1) = some b) (small : b.toNat < 128) :
    let v := (a.toNat - 128) * 128 + b.toNat
    ∃ u, Codec.runGet s l = .ok (2, u) ∧
      u.events.back? = some ⟨.store, .result, l.result, 8, v⟩ ∧
      ∀ i, i < 8 → byteAt? u (l.result + i) = some (v / 256^i).toUInt8 := by
  obtain ⟨hs, ok⟩ := Proofs.get_two s l a b hl hr ha large hb small
  rw [get_eq s l hs]
  exact ok

/-- Both public calls succeed, return the measured count and recover the
original word in the final data event and all eight little-endian bytes. -/
theorem roundtrip (x : UInt64) (s : State) (l : Layout)
    (hx : x.toNat < 16384) (hl : l.valid)
    (hb : backed s l.buffer (width x).toNat) (hr : backed s l.result 8) :
    ∃ t u, Codec.runPut x s l = .ok (measured x, t) ∧ shortInput t l ∧
      Codec.runGet t l = .ok (measured x, u) ∧
      u.events.back? = some ⟨.store, .result, l.result, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → byteAt? u (l.result + i) = some (x.toNat / 256^i).toUInt8 := by
  obtain ⟨t, u, hp, hs, hg, bytes⟩ := Proofs.roundtrip x s l hx hl hb hr
  rw [← width_eq_measured x hx]
  exact ⟨t, u, (put_eq x s l hx).trans hp, hs, (get_eq t l hs).trans hg, bytes⟩

/-- A finite outcome exists and is unique, even when it is a memory fault. -/
theorem exec_iff (c : Call) (s : State) (l : Layout)
    (domain : c.allowed s l) (y : Except Codec.Fault (UInt64 × State)) :
    Exec c s l y ↔ y = callSpec c s l :=
  Proofs.exec_iff c s l domain y

/-- Arbitrary finite mixes of lengths and short puts need no state premise. -/
theorem inDomain_of_no_get (cs : List Call) (s : State) (l : Layout)
    (noGet : Call.get ∉ cs) (short : ∀ x, Call.put x ∈ cs → x.toNat < 16384) :
    InDomain cs s l :=
  Proofs.inDomain_of_no_get cs s l noGet short

/-- Independent finite executions agree on the ordered returns and complete
final state, or the first fault. Each reached get must have short input. -/
theorem execs_iff (cs : List Call) (s : State) (l : Layout)
    (domain : InDomain cs s l) (y : Except Codec.Fault (List UInt64 × State)) :
    Execs cs s l y ↔ y = callsSpec cs s l :=
  Proofs.execs_iff cs s l domain y

end Silmaril.Machine.Ghidra.Varint.Short
