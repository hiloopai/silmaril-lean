module

public import Silmaril.Cerberus.Bmc.PreexecCat.Defs

/-! Concrete finite read-from and coherence witness inputs for Cerberus `GenericModel`.
This is a check of supplied facts, not enumeration, SMT, or CAT consistency. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.BaseWitness

open Cat Preexec PreexecCat

inductive Kind where
  | load | store | rmw | other
  deriving DecidableEq, Repr

def Kind.isRead : Kind → Bool
  | .load | .rmw => true
  | _ => false

def Kind.isWrite : Kind → Bool
  | .store | .rmw => true
  | _ => false

/-- Results of source value expressions, not an encoding of `Loaded`.
Pair arguments are `(read, selected source)`. Indexed facts refer to the element
at source index `read-address-index - source-base-address-index` (no division).
`integerRange` is `none` for non-integer read ctypes; `some b` is the result of
all `assert_initial_range` obligations for that integer read. -/
structure ValueFacts (n : Nat) where
  wholeWriteUnspecified : Fin n → Bool
  indexedWriteUnspecified : Fin n → Fin n → Bool
  readSpecified : Fin n → Bool
  integerRange : Fin n → Option Bool
  readEqIndexed : Fin n → Fin n → Bool

structure Witness (n : Nat) where
  kind : Fin n → Kind
  /-- Supplied directional location facts. No equivalence laws are assumed. -/
  sameLoc : Matrix n
  /-- Total event choice as in the source. For inactive reads and nonreads the
  checker places no condition on the selected event. -/
  rfInv : Fin n → Fin n
  clock : Fin n → Int
  value : ValueFacts n

variable {n : Nat}

/-- Raw, oriented source-to-read; not itself a check that the source is a write. -/
def Witness.rf (w : Witness n) : Matrix n :=
  fun a b => (w.kind b).isRead && (w.rfInv b == a)

/-- Raw strict clock order on same-location write pairs, independent of activity. -/
def Witness.co (w : Witness n) : Matrix n :=
  fun a b => decide (w.clock a < w.clock b) && (w.kind a).isWrite &&
    (w.kind b).isWrite && w.sameLoc a b

def ValueFacts.unspecified (f : ValueFacts n) (r s : Fin n) : Bool :=
  f.indexedWriteUnspecified r s || f.wholeWriteUnspecified s

def ValueFacts.check (f : ValueFacts n) (r s : Fin n) : Bool :=
  if f.unspecified r s then f.readSpecified r && (f.integerRange r).getD true
  else f.readEqIndexed r s

/-- Only an active load or RMW must have a valid source. The location test is
`same_loc (read, source)` even though raw RF is oriented the other way. -/
def Witness.checkRead (w : Witness n) (active : Fin n → Bool) (r : Fin n) : Bool :=
  if (w.kind r).isRead && active r then
    let s := w.rfInv r
    (w.kind s).isWrite && w.sameLoc r s && w.value.check r s && active s
  else true

def Witness.checkPair (w : Witness n) (active : Fin n → Bool) (a b : Fin n) : Bool :=
  if (w.kind a).isWrite && (w.kind b).isWrite && active a && active b &&
      (a != b) && w.sameLoc a b then
    w.clock a != w.clock b
  else true

/-- Applies to every event, including inactive events and nonwrites. -/
def Witness.checkClock (w : Witness n) (initial : Fin n → Bool) (a : Fin n) : Bool :=
  if initial a then w.clock a == 0 else decide (0 < w.clock a)

def Witness.check (w : Witness n) (active initial : Fin n → Bool) : Bool :=
  let vs := vertices n
  vs.all (w.checkRead active) &&
    vs.all (fun a => vs.all (w.checkPair active a)) && vs.all (w.checkClock initial)

/-- Pointwise value obligation for the selected source. `none` carries no range check. -/
def ValueFacts.Allows (f : ValueFacts n) (r s : Fin n) : Prop :=
  if f.indexedWriteUnspecified r s = true ∨ f.wholeWriteUnspecified s = true then
    f.readSpecified r = true ∧ f.integerRange r ≠ some false
  else f.readEqIndexed r s = true

/-- The three checked assertion families; no constraints on other CAT primitives. -/
def Witness.Valid (w : Witness n) (active initial : Fin n → Bool) : Prop :=
  (∀ r, (w.kind r).isRead = true ∧ active r = true →
    let s := w.rfInv r
    (w.kind s).isWrite = true ∧ w.sameLoc r s = true ∧ w.value.Allows r s ∧ active s = true) ∧
  (∀ a b, (w.kind a).isWrite = true ∧ (w.kind b).isWrite = true ∧ active a = true ∧
    active b = true ∧ a ≠ b ∧ w.sameLoc a b = true → w.clock a ≠ w.clock b) ∧
  (∀ a, if initial a then w.clock a = 0 else 0 < w.clock a)

/-- Simultaneously replace the raw `rf`, `co`, and `loc` inputs. CAT's `rfInv`
remains the converse of raw RF, not a matrix of the unfiltered `rfInv` choice. -/
def Witness.extendEnv (w : Witness n) (η : Env n) : Env n :=
  { η with rel := fun r => match r with
      | .rf => w.rf
      | .co => w.co
      | .loc => w.sameLoc
      | r => η.rel r }

variable {σ : Type}

/-- Feed the witness into the `ExtraInputs`-based adapter in its finite vertex space.
Neither this function nor CAT evaluation implicitly checks the witness. -/
def toEnv (p : Preexecution σ) (v : σ) (extra : ExtraInputs) (w : Witness (ids p).length) :
    Env (ids p).length := w.extendEnv (PreexecCat.toEnv p v extra)

/-- Check on the same universe as `toEnv`, using Preexec guard valuation and partition. -/
def checkPreexec (p : Preexecution σ) (v : σ) (w : Witness (ids p).length) : Bool :=
  w.check (fun a => activeB p v (actionId p a))
    (fun a => p.initialActions.any fun i => i.id == actionId p a)

end Silmaril.Cerberus.Bmc.BaseWitness
