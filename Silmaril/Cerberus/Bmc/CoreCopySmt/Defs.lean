module

public import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
public import Silmaril.Logic.Smt.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreCopySmt

open CoreVariadic Preexec PreexecCat
open Silmaril.Logic.Smt

/-- The caller supplies shared terms in the existing SMT declaration space.
The copy compiler neither allocates symbols nor chooses memory values. -/
structure Inputs (n : Nat) where
  active : Fin n → Term
  readPresent : Fin n → Term
  storePresent : Fin n → Term
  readResult : Fin n → Term
  storePayload : Fin n → Term

/-- The two terms must evaluate at their expected sorts even when the cell
is absent. The integer in an absent cell is not part of the decoded value. -/
def Decodes (Γ : List (String × Ty)) (ρ : Model) (present payload : Term) (value : Option Int) : Prop :=
  ∃ (b : Bool) (z : Int), present.eval Γ ρ = some (.bool b) ∧ payload.eval Γ ρ = some (.int z) ∧
    value = (if b then some z else none)

structure Inputs.Agrees {n : Nat} (x : Inputs n) (Γ : List (String × Ty)) (ρ : Model)
    (active : Fin n → Bool) (values : ScalarValues n) : Prop where
  activeEval : ∀ i, (x.active i).eval Γ ρ = some (.bool (active i))
  read : ∀ i, Decodes Γ ρ (x.readPresent i) (x.readResult i) (values.readResult i)
  store : ∀ i, Decodes Γ ρ (x.storePresent i) (x.storePayload i) (values.storePayload i)

def integer : Int → Term
  | .ofNat n => .int n
  | .negSucc n => .app .sub (.cons (.int (n+1)) .nil)

/-- Use the same fixed integer observations as the caller's value-side checks.
Zero is a dummy term only when the presence bit is false. -/
def Inputs.literals {n : Nat} (active : Fin n → Bool) (values : ScalarValues n) : Inputs n :=
  ⟨fun i => .bool (active i), fun i => .bool (values.readResult i).isSome,
    fun i => .bool (values.storePayload i).isSome, fun i => integer ((values.readResult i).getD 0),
    fun i => integer ((values.storePayload i).getD 0)⟩

/-- Destination activity guards the operand obligation. Presence, source
activity, and integer equality are conjuncts, not RF selectors. -/
def copyTerm {n : Nat} (x : Inputs n) (l r : Fin n) : Term :=
  -- `=` is polymorphic in this AST. The neutral addition forces its
  -- operand sort to Int, even if a caller accidentally supplies two Booleans.
  let readInt := Term.app .add (.ofList [x.readResult l, .int 0])
  .app .imp (.ofList [x.active r, .app .and (.ofList [x.active l, x.readPresent l, x.storePresent r,
    .app .eq (.ofList [readInt, x.storePayload r])])])

def copyTerms {n : Nat} (x : Inputs n) (pairs : List (Fin n × Fin n)) : List Term :=
  pairs.map fun (l, r) => copyTerm x l r

variable {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}

/-- Emit assertions in the exact raw motif order; no use of `po` or RF. -/
def assertions (table : CopyTable m raw) (x : Inputs (ids m.preexec).length) : List Term :=
  copyTerms x table.pairs

/-- Denotation of an assertion block in a caller-owned declaration space. -/
def Holds (Γ : List (String × Ty)) (ρ : Model) (ts : List Term) : Prop :=
  ∀ t ∈ ts, t.eval Γ ρ = some (.bool true)

end Silmaril.Cerberus.Bmc.CoreCopySmt
