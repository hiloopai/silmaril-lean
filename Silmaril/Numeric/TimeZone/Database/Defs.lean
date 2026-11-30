module

public import Silmaril.Numeric.TimeZone.Named.Defs

/-! # Queries over partial named-zone databases -/

@[expose] public section

namespace Silmaril.Numeric.TimeZone

open Timestamp

/-- Records and aliases occupy one namespace of opaque string keys. -/
inductive DatabaseEntry where
  | zone (record : NamedZone)
  | alias (target : String)

/-- A pure snapshot. `none` means the snapshot has no information for this key. -/
structure Database where
  entry : String → Option DatabaseEntry

namespace Database

inductive LookupError where
  | unknownName (key : String)
  | missingTarget (key : String)
  | cycle (repeatedKey : String)
  | hopLimit (aliasKey : String)
  deriving DecidableEq, Repr

/-- One database read, including a missing entry or the terminal zone record. -/
structure Read where
  key : String
  entry : Option DatabaseEntry

structure Observation (α : Type) where
  trace : List Read
  result : Except LookupError α

inductive Operation : Type → Type where
  | toLocal {unit : TickUnit} (instant : Ticks .utcInstant unit) : Operation (Option WallTime)
  | resolveLocal {unit : TickUnit} (wall : Ticks .localReading unit) : Operation LocalResolution

structure Query (α : Type) where
  key : String
  maxHops : Nat
  operation : Operation α

def Operation.run {α : Type} (operation : Operation α) (zone : NamedZone) : α :=
  match operation with
  | .toLocal instant => zone.toLocal? instant
  | .resolveLocal wall => zone.resolveLocal wall

namespace Internal

/-- `seen` contains the keys of the aliases already followed. The current key
    is read even at zero remaining hops. A closing cycle edge takes precedence
    over hop exhaustion, and its target is already in the path. -/
def resolveFrom (db : Database) (key : String) (seen : List String) (remaining : Nat) :
    Observation NamedZone :=
  let entry := db.entry key
  let rest : Observation NamedZone :=
    match entry with
    | none => ⟨[], .error (if seen.isEmpty then .unknownName key else .missingTarget key)⟩
    | some (.zone zone) => ⟨[], .ok zone⟩
    | some (.alias target) =>
      if target ∈ key :: seen then ⟨[], .error (.cycle target)⟩
      else match remaining with
        | 0 => ⟨[], .error (.hopLimit key)⟩
        | n + 1 => resolveFrom db target (key :: seen) n
  ⟨⟨key, entry⟩ :: rest.trace, rest.result⟩
termination_by structural remaining

end Internal

/-- Trace reads start at the requested key in traversal order. The operation
    uses only the resolved zone record and the supplied timestamp. -/
def query {α : Type} (db : Database) (request : Query α) : Observation α :=
  let resolved := Internal.resolveFrom db request.key [] request.maxHops
  ⟨resolved.trace, resolved.result.map request.operation.run⟩

/-- Replay requires matching both present and absent reads. -/
def MatchesTrace (db : Database) (trace : List Read) : Prop :=
  ∀ read ∈ trace, db.entry read.key = read.entry

/-- Information can be added at unknown keys while preserving known entries. -/
def IncludedIn (small large : Database) : Prop :=
  ∀ ⦃key : String⦄ ⦃entry : DatabaseEntry⦄, small.entry key = some entry → large.entry key = some entry

/-- Every key known to both snapshots has exactly the same entry. -/
def Compatible (left right : Database) : Prop :=
  ∀ ⦃key : String⦄ ⦃a b : DatabaseEntry⦄,
    left.entry key = some a → right.entry key = some b → a = b

/-- Prefer the left entry where present. Compatibility makes this an upper
    bound for both inputs in `IncludedIn`. -/
def union (left right : Database) : Database where
  entry key := match left.entry key with
    | some entry => some entry
    | none => right.entry key

end Database
end Silmaril.Numeric.TimeZone
