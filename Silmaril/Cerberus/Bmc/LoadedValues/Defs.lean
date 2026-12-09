module

public import Silmaril.Cerberus.Bmc.SameLoc.Defs

/-! Evaluated integer payload fragment of Cerberus BMC `Loaded`. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.LoadedValues

open BaseWitness Cat

/-- `τ` represents evaluated `CtypeSort` values, not the payload's integer ctype.
Its equality must preserve and reflect source tag equality. -/
inductive Scalar (τ : Type) where
  | specified (value : Int)
  | unspecified (tag : τ)
  deriving DecidableEq, Repr

def Scalar.isUnspecified {τ : Type} : Scalar τ → Bool
  | .specified _ => false
  | .unspecified _ => true

/-- Only the latter constructor needs an external evaluation premise: the
specified-value accessor on an unspecified scalar is not fixed by its tag. -/
inductive ReadPayload (τ : Type) where
  | specified (value : Int)
  | unspecified (tag : τ) (evaluatedAccessor : Int)

def ReadPayload.scalar {τ : Type} : ReadPayload τ → Scalar τ
  | .specified i => .specified i
  | .unspecified tag _ => .unspecified tag

def ReadPayload.accessor {τ : Type} : ReadPayload τ → Int
  | .specified i | .unspecified _ i => i

/-- Evaluated `ivmin_map` and `ivmax_map` entries for the read's Basic Integer ctype. -/
structure Bounds where
  min : Int
  max : Int

def Bounds.contains (b : Bounds) (i : Int) : Prop := b.min ≤ i ∧ i ≤ b.max

instance (b : Bounds) (i : Int) : Decidable (b.contains i) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure Read (τ : Type) where
  payload : ReadPayload τ
  bounds : Bounds

/-- A specified SMT array is total on integer indices, but a snapshot may know
only some selections. `none` is missing evidence, not an array value.
Whole-unspecified arrays are outside this fragment. -/
inductive Write (τ : Type) where
  | scalar (value : Scalar τ)
  | specifiedArray (select : Int → Option (Scalar τ))

def Write.isUnspecified {τ : Type} : Write τ → Bool
  | .scalar v => v.isUnspecified
  | .specifiedArray _ => false

def Write.indexed {τ : Type} (w : Write τ) (diff : Int) : Option (Scalar τ) :=
  match w with
  | .scalar v => some v
  | .specifiedArray select => select diff

structure Snapshot (n : Nat) (τ : Type) where
  span : Fin n → SameLoc.Span
  read : Fin n → Option (Read τ)
  write : Fin n → Option (Write τ)

variable {n : Nat} {τ : Type}

def Snapshot.diff (d : Snapshot n τ) (r s : Fin n) : Int :=
  (d.span r).base.index - (d.span s).base.index

def Snapshot.indexed (d : Snapshot n τ) (r s : Fin n) : Option (Scalar τ) :=
  (d.write s).bind fun w => w.indexed (d.diff r s)

/-- The source value branch on resolved integer payloads. The outer `Loaded`
constructors of both equality operands are `base`, then `base_loaded_int`. -/
def Allows (r : Read τ) (w : Write τ) (indexed : Scalar τ) : Prop :=
  if indexed.isUnspecified = true ∨ w.isUnspecified = true then
    r.payload.scalar.isUnspecified = false ∧ r.bounds.contains r.payload.accessor
  else r.payload.scalar = indexed

/-- Unused entries of the total `ValueFacts` type have placeholders. Use `build`
to check that no read, write, or read/write selection actually needs a placeholder. -/
def Snapshot.facts [DecidableEq τ] (d : Snapshot n τ) : ValueFacts n where
  wholeWriteUnspecified s := ((d.write s).map Write.isUnspecified).getD false
  indexedWriteUnspecified r s := ((d.indexed r s).map Scalar.isUnspecified).getD false
  readSpecified r := ((d.read r).map (! ·.payload.scalar.isUnspecified)).getD false
  integerRange r := (d.read r).map fun rd => decide (rd.bounds.contains rd.payload.accessor)
  readEqIndexed r s := ((d.read r).bind fun rd =>
    (d.indexed r s).map fun ix => decide (rd.payload.scalar = ix)).getD false

/-- Check fragment coverage, not assertion validity. Inactive events are not
exempt. No absent or wrongly typed read/write selection is accepted. -/
def Snapshot.covers (d : Snapshot n τ) (kind : Fin n → Kind) : Bool :=
  (vertices n).all (fun r => !(kind r).isRead || (d.read r).isSome) &&
  (vertices n).all (fun s => !(kind s).isWrite || (d.write s).isSome) &&
  (vertices n).all (fun r => (vertices n).all fun s =>
    !((kind r).isRead && (kind s).isWrite) || (d.indexed r s).isSome)

def build [DecidableEq τ] (d : Snapshot n τ) (kind : Fin n → Kind) : Option (ValueFacts n) :=
  if d.covers kind then some d.facts else none

/-- Replaces only the value inputs. Does not check that RF (or the candidate
as a whole) is valid. -/
def buildCandidate [DecidableEq τ] (d : Snapshot n τ) (c : ConcreteRC11.Candidate n) :
    Option (ConcreteRC11.Candidate n) :=
  (build d c.witness.kind).map fun value => { c with value }

/-- Evaluated `well_formed_rf` on the supported snapshot. Missing resolution
cannot establish the active read's conclusion. -/
def ReadFrom (d : Snapshot n τ) (w : Witness n) (active : Fin n → Bool) (r : Fin n) : Prop :=
  (w.kind r).isRead = true ∧ active r = true →
    let s := w.rfInv r
    (w.kind s).isWrite = true ∧ w.sameLoc r s = true ∧
    (∃ rd wr ix, d.read r = some rd ∧ d.write s = some wr ∧
      wr.indexed (d.diff r s) = some ix ∧ Allows rd wr ix) ∧ active s = true

end Silmaril.Cerberus.Bmc.LoadedValues
