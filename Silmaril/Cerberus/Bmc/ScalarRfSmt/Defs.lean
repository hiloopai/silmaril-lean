module

public import Silmaril.Cerberus.Bmc.CoreCopySmt.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ScalarRfSmt

open CoreVariadic CoreCopySmt Preexec PreexecCat
open WitnessSmt Silmaril.Logic.Smt
open FiniteGuarded (and)

/-- Supplied signed scalar observations: exact evaluated base address, and
inclusive signed bounds for the rank. No address or ABI evaluation is done. -/
structure Site where
  rank : IntegerBaseType
  base : Int
  lo : Int
  hi : Int
  deriving DecidableEq

abbrev Sites (n : Nat) := Fin n → Option Site

/-- Explicitly exclude the old unspecified-write cases. Both sites must
agree in rank, evaluated base (offset zero), and supplied signed bounds.
Even a declared compatible site still needs activity and specified values. -/
def eligible {n : Nat} (sites : Sites n) (x : Fixed n) (r s : Fin n) : Bool :=
  (x.kind r == .load) && (x.kind s == .store) && x.sameLoc r s && !x.value.unspecified r s &&
  (match sites r, sites s with
   | some a, some b => decide (a = b ∧ a.lo ≤ a.hi)
   | _, _ => false)

def within {n : Nat} (sites : Sites n) (i : Fin n) (v : Int) : Bool :=
  match sites i with
  | none => false
  | some a => decide (a.lo ≤ v ∧ v ≤ a.hi)

def pairValue {n : Nat} (sites : Sites n) (values : ScalarValues n) (r s : Fin n) : Bool :=
  match values.readResult r, values.storePayload s with
  | some v, some u => within sites r v && v == u
  | _, _ => false

/-- The unmodified fixed witness script checks the static gate and all
non-value clauses. The symbolic RF block below is also required. Neither
specialization offers an unspecified-write fallback. -/
def gateFixed {n : Nat} (sites : Sites n) (x : Fixed n) : Fixed n :=
  { x with value := ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, eligible sites x⟩ }

/-- Existing finite value checks instantiated by these model observations.
Old unspecified-source flags are respected by `eligible`; such pairs can
never pass in this specified-only profile. -/
def decodedFixed {n : Nat} (sites : Sites n) (x : Fixed n) (values : ScalarValues n) : Fixed n :=
  { x with value := ⟨fun _ => false, fun _ _ => false, fun i => (values.readResult i).isSome,
      fun i => some ((values.readResult i).elim false (within sites i)),
      fun r s => eligible sites x r s && pairValue sites values r s⟩ }

/-- Tie witness roles, activity and structural relations to the same
carrier as the copy table. Thread tags and location/unspecified observations
are supplied separately; no address or initial write is inferred. -/
def onPreexec {σ : Type} (m : CoreActionMetadata.Generated σ) (v : σ)
    (thread : Vertex m.preexec → ConcreteRC11.Thread) (loc : Cat.Matrix (ids m.preexec).length)
    (value : BaseWitness.ValueFacts (ids m.preexec).length) : Fixed (ids m.preexec).length :=
  (PreexecSmt.Metadata.mk (fun i => ⟨thread i, (m.entry i).form⟩) loc value).fixed v

def boundTerm {n : Nat} (sites : Sites n) (terms : Inputs n) (r : Fin n) : Term :=
  match sites r with
  | none => .bool false
  | some a => and (bin .le (integer a.lo) (terms.readResult r)) (bin .le (terms.readResult r) (integer a.hi))

/-- For an active read, test the *actual witness selector*. The same symbolic
cells are used as in `copyTerm`, but here `s` is the putative RF source.
Store activity is required independently of the guard in `copyTerm`. -/
def selectedTerm {n : Nat} (sites : Sites n) (x : Fixed n) (terms : Inputs n) (r s : Fin n) : Term :=
  if (x.kind r).isRead && x.active r then
    bin .imp (bin .eq (rfTerm r) (.int s.val))
      (and (.bool (eligible sites x r s))
        (and (terms.active s) (and (boundTerm sites terms r) (copyTerm terms r s))))
  else .bool true

def rfAssertions {n : Nat} (sites : Sites n) (x : Fixed n) (terms : Inputs n) : List Term :=
  (Cat.vertices n).flatMap fun r => (Cat.vertices n).map (selectedTerm sites x terms r)

/-- Both blocks are checked under the same assignment. The merged fixed
script keeps its original declaration context; the value block may refer
to additional caller declarations, including shared value terms. -/
def JointHolds {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (sites : Sites (ids m.preexec).length) (x : Fixed (ids m.preexec).length)
    (terms : Inputs (ids m.preexec).length) (Γ : List (String × Ty)) (ρ : Model) : Prop :=
  ((Γ.all fun d => (ρ d.1).hasSort d.2) = true) ∧ (WitnessSmt.script (gateFixed sites x)).Holds ρ ∧
  CoreCopySmt.Holds Γ ρ (rfAssertions sites x terms ++ CoreCopySmt.assertions table terms)

end Silmaril.Cerberus.Bmc.ScalarRfSmt
