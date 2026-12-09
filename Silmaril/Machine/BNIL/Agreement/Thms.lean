module

public import Silmaril.Machine.BNIL.Agreement.Defs
public import Silmaril.Machine.BNIL.Agreement.GetDefs
import Silmaril.Proofs.Machine.BNIL.Agreement.Get
import Silmaril.Proofs.Machine.BNIL.Agreement.Calls
import Silmaril.Proofs.Machine.BNIL.Agreement.Finite
import Silmaril.Proofs.Machine.BNIL.Agreement.Length
import Silmaril.Proofs.Machine.BNIL.Agreement.Put
import Silmaril.Proofs.Machine.BNIL.Agreement.Top

public section

namespace Silmaril.Machine.BNIL.Agreement

/-- The measured group count reaches ten exactly for words with their top bit set. -/
theorem measured_eq_ten_iff (x : UInt64) : measured x = 10 ↔ 0x8000000000000000 ≤ x :=
  Proofs.measured_eq_ten_iff x

/-- Finite outcomes are deterministic even for different witness budgets. -/
theorem exec_unique {p : Program} {l : MemoryLayout} {c : Invocation} {s : State}
    {a b : Except String (UInt64 × State)} (ha : Exec p l c s a) (hb : Exec p l c s b) :
    a = b :=
  Proofs.exec_unique ha hb

/-- Determinism extends to any invocation list. -/
theorem execs_unique {p : Program} {l : MemoryLayout} {cs : List Invocation} {s : State}
    {a b : Except String RunResult} (ha : Execs p l cs s a) (hb : Execs p l cs s b) :
    a = b :=
  Proofs.execs_unique ha hb

/-- The complete finite outcome relation for the length ABI, with no budget premise. -/
theorem length_exec_iff (p : Program) (l : MemoryLayout) (tag x sp : UInt64) (s : State)
    (valid : l.valid = true)
    (hp : p.functions[3]? = some lengthLL ∨ p.functions[3]? = some lengthML ∨
      p.functions[3]? = some lengthHL) (out : Except String (UInt64 × State)) :
    Exec p l ⟨tag, 3, [x, sp]⟩ s out ↔ out = .ok (measured x, s) :=
  Proofs.length_exec_iff p l tag x sp s valid hp out

/-- The singleton trial returns the length and preserves the initial state. -/
theorem length_execs_iff (p : Program) (l : MemoryLayout) (tag x sp : UInt64) (s : State)
    (valid : l.valid = true)
    (hp : p.functions[3]? = some lengthLL ∨ p.functions[3]? = some lengthML ∨
      p.functions[3]? = some lengthHL) (out : Except String RunResult) :
    Execs p l [⟨tag, 3, [x, sp]⟩] s out ↔ out = .ok ⟨#[measured x], s⟩ :=
  Proofs.length_execs_iff p l tag x sp s valid hp out

/-- Each tier has exactly the same unique finite outcome for this call. -/
theorem fixture_exec {ll ml hl : Program} (link : Linked ll ml hl) (l : MemoryLayout)
    (c : Invocation) (hc : Covered c) (s : State) :
    SameOutcome (Exec ll l c s) (Exec ml l c s) (Exec hl l c s) :=
  Proofs.fixture_exec link l c hc s

/-- Each tier has exactly the same unique finite outcome for this trial. -/
theorem fixture_execs {ll ml hl : Program} (link : Linked ll ml hl) (l : MemoryLayout)
    (cs : List Invocation) (hc : ∀ c ∈ cs, Covered c) (s : State) :
    SameOutcome (Execs ll l cs s) (Execs ml l cs s) (Execs hl l cs s) :=
  Proofs.fixture_execs link l cs hc s

/-- The decoder reads only the initialized short input, then checks the
eight-byte destination. No disjointness of the two addresses is required. -/
theorem get_eq (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (fuel : Nat) (hf : 15 ≤ fuel)
    (hp : Decoder p getLL ∨ Decoder p getML ∨ Decoder p getHL) (input : ShortInput s src a b) :
    run p l tag 2 [src, dst, sp] s fuel = getShort l tag src dst a b s :=
  Proofs.Get.get_eq p l tag src dst sp s a b fuel hf hp input

theorem get_exec_iff (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (hp : Decoder p getLL ∨ Decoder p getML ∨ Decoder p getHL)
    (input : ShortInput s src a b) (out : Except String (UInt64 × State)) :
    Exec p l ⟨tag, 2, [src, dst, sp]⟩ s out ↔ out = getShort l tag src dst a b s :=
  Proofs.get_exec_iff p l tag src dst sp s a b hp input out

/-- All tiers have exactly one common outcome, including access errors. -/
theorem decoder_exec {ll ml hl : Program} (hll : Decoder ll getLL) (hml : Decoder ml getML)
    (hhl : Decoder hl getHL) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (input : ShortInput s src a b) :
    let c := Invocation.mk tag 2 [src, dst, sp]
    SameOutcome (Exec ll l c s) (Exec ml l c s) (Exec hl l c s) :=
  Proofs.decoder_exec hll hml hhl l tag src dst sp s a b input

/-- Each lift terminates on every word without touching memory or the trace. -/
theorem length_eq (p : Program) (l : MemoryLayout) (tag x sp : UInt64) (s : State)
    (fuel : Nat) (hf : 50 ≤ fuel) (valid : l.valid = true)
    (hp : p.functions[3]? = some lengthLL ∨ p.functions[3]? = some lengthML ∨
      p.functions[3]? = some lengthHL) :
    run p l tag 3 [x, sp] s fuel = .ok (measured x, s) :=
  Proofs.length_eq p l tag x sp s fuel hf valid hp

/-- The two short paths include every store and both access checks. -/
theorem put_eq (p : Program) (l : MemoryLayout) (tag addr x sp : UInt64) (s : State)
    (fuel : Nat) (hf : 10 ≤ fuel) (hx : x ≤ 16383)
    (hp : p.functions[0]? = some putLL ∨ p.functions[0]? = some putML ∨
      p.functions[0]? = some putHL) :
    run p l tag 0 [addr, x, sp] s fuel = putShort l tag addr x s :=
  hp.elim (fun h => Proofs.putLL_eq p l tag addr x sp s fuel hf h hx) fun h =>
    h.elim (fun m => Proofs.putML_eq p l tag addr x sp s fuel hf m hx)
      (fun g => Proofs.putHL_eq p l tag addr x sp s fuel hf g hx)

/-- Larger words reach the same helper ABI after three ticks. Each equation
is internal to one program and leaves its helper unconstrained. -/
theorem put_tail (p : Program) (l : MemoryLayout) (tag addr x sp : UInt64) (s : State)
    (k : Nat) (hx : 16383 < x)
    (hp : p.functions[0]? = some putLL ∨ p.functions[0]? = some putML ∨
      p.functions[0]? = some putHL) :
    run p l tag 0 [addr, x, sp] s (k + 3) = run p l tag 1 [addr, x, sp] s k :=
  hp.elim (fun h => Proofs.putLL_tail p l tag addr x sp s k h hx) fun h =>
    h.elim (fun m => Proofs.putML_tail p l tag addr x sp s k m hx)
      (fun g => Proofs.putHL_tail p l tag addr x sp s k g hx)

/-- Same-input single-call agreement composes because it quantifies over
every starting state, including states produced by earlier calls. -/
theorem calls {domain : Invocation → Prop} {ll ml hl : Program} {l : MemoryLayout}
    {fuel : Nat} (agree : AgreesOn domain ll ml hl l fuel) (cs : List Invocation)
    (hc : ∀ c ∈ cs, domain c) (s : State) : AgreeCalls ll ml hl l cs s fuel :=
  Proofs.calls agree cs hc s

theorem covered {ll ml hl : Program} (link : Linked ll ml hl) (l : MemoryLayout)
    (fuel : Nat) (hf : 50 ≤ fuel) : AgreesOn Covered ll ml hl l fuel :=
  Proofs.covered link l fuel hf

/-- Exact three-way equality for any mix of covered calls on the linked programs. -/
theorem fixture_calls {ll ml hl : Program} (link : Linked ll ml hl) (l : MemoryLayout)
    (fuel : Nat) (hf : 50 ≤ fuel) (cs : List Invocation) (hc : ∀ c ∈ cs, Covered c)
    (s : State) : AgreeCalls ll ml hl l cs s fuel :=
  calls (covered link l fuel hf) cs hc s

/-- Closed certificate for the fixture's program shape. The helper and decoder
can differ arbitrarily between tiers. Neither is reached by a covered call. -/
theorem linked_slots (a b c d e f : Function) :
    Linked ⟨#[putLL, a, b, lengthLL]⟩ ⟨#[putML, c, d, lengthML]⟩
      ⟨#[putHL, e, f, lengthHL]⟩ :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end Silmaril.Machine.BNIL.Agreement
