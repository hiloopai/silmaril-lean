module

public import Silmaril.Machine.BNIL.Agreement.Defs
import Silmaril.Proofs.Machine.BNIL.Agreement.Calls
import Silmaril.Proofs.Machine.BNIL.Agreement.Length
import Silmaril.Proofs.Machine.BNIL.Agreement.Put

public section

namespace Silmaril.Machine.BNIL.Agreement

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
