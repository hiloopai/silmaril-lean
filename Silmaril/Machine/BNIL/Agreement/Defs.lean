module

public import Silmaril.Machine.BNIL.Agreement.Fixtures
public import Silmaril.Machine.BNIL.Agreement.PutDefs

@[expose] public section

namespace Silmaril.Machine.BNIL.Agreement

/-- Shared live values at the loop header. The counter is observed at 32 bits. -/
def bump (c : UInt64) : UInt64 := mask 32 (mask 32 c + 1)

/-- Length loop with a structural bound. The proof shows a zero remainder
before the bound runs out, for every initial 64-bit word. -/
def countGroups : Nat → UInt64 → UInt64 → UInt64
  | 0, _, c => c
  | n + 1, x, c =>
    if x >>> 7 == 0 then bump c else countGroups n (x >>> 7) (bump c)

/-- The lifted length function counts seven-bit groups even above 2^63. -/
def measured (x : UInt64) : UInt64 := countGroups 10 x 0

/-- Only syntax is checked. No constraint on the other functions or on any execution. -/
abbrev Linked (ll ml hl : Program) : Prop :=
  (ll.functions[3]? = some lengthLL ∧ ll.functions[0]? = some putLL) ∧
  (ml.functions[3]? = some lengthML ∧ ml.functions[0]? = some putML) ∧
  (hl.functions[3]? = some lengthHL ∧ hl.functions[0]? = some putHL)

/-- Calls with complete agreement proofs, at arbitrary addresses and tags. -/
inductive Covered : Invocation → Prop where
  | length (tag x sp) : Covered ⟨tag, 3, [x, sp]⟩
  | put (tag addr x sp) (small : x ≤ 16383) : Covered ⟨tag, 0, [addr, x, sp]⟩

/-- Same-input agreement on the entire interpreter outcome. Errors carry a
diagnostic. Success includes the complete byte map and ordered event array. -/
def AgreesOn (domain : Invocation → Prop) (ll ml hl : Program) (layout : MemoryLayout)
    (fuel : Nat) : Prop :=
  ∀ call, domain call → ∀ s : State,
    let observe := fun p => run p layout call.tag call.target call.args s fuel
    observe ll = observe ml ∧ observe ml = observe hl

/-- Ordered returns and final state, or the first error, for a shared call list. -/
def AgreeCalls (ll ml hl : Program) (layout : MemoryLayout) (calls : List Invocation)
    (s : State) (fuel : Nat) : Prop :=
  let observe := fun p => runInvocations p layout calls s fuel
  observe ll = observe ml ∧ observe ml = observe hl

/-- A finite semantic outcome has its own witness budget. The interpreter's
resource diagnostic does not count as a trap. -/
def Exec (p : Program) (l : MemoryLayout) (call : Invocation) (initial : State)
    (out : Except String (UInt64 × State)) : Prop :=
  ∃ fuel, run p l call.tag call.target call.args initial fuel = out ∧
    out ≠ .error "instruction budget exhausted"

/-- A single witness supplies a fresh budget to each top-level call in the list. -/
def Execs (p : Program) (l : MemoryLayout) (cs : List Invocation) (initial : State)
    (out : Except String RunResult) : Prop :=
  ∃ fuel, runInvocations p l cs initial fuel = out ∧
    out ≠ .error "instruction budget exhausted"

/-- All three relations are inhabited and have exactly one common outcome.
The witnesses of the relations need not use the same instruction budget. -/
def SameOutcome {α : Type} (a b c : α → Prop) : Prop :=
  ∃ out, ∀ r, (a r ↔ r = out) ∧ (b r ↔ r = out) ∧ (c r ↔ r = out)

end Silmaril.Machine.BNIL.Agreement
