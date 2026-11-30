module

public import Silmaril.Servers.Redis.Data.Sequential.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Hash.Counted

inductive Condition where
  | unconditional
  | fnx
  | fxx
  deriving DecidableEq, Repr

/-- Decoded counted FIELDS forms. The mandatory first argument makes the block
nonempty. The decoder has already validated the count and options. -/
inductive Command where
  | hgetdel (key : Key) (first : Bytes) (more : List Bytes)
  | hgetex (key : Key) (first : Bytes) (more : List Bytes)
  | hsetex (key : Key) (condition : Condition) (keepTTL : Bool) (first : Field) (more : List Field)
  deriving DecidableEq, Repr

/-- A missing key gives an empty set of bindings. Stored hashes are nonempty. -/
def lookup (store : Store) (key : Key) : Except Error (List Field) :=
  match store key with
  | none => .ok []
  | some (.hash hash) => .ok hash.entries
  | some _ => .error .wrongType

def fieldValue (entries : List Field) (field : Bytes) : Option Bytes :=
  (entries.find? fun entry => entry.1 == field).map Prod.snd

def fieldReply (entries : List Field) (field : Bytes) : Reply :=
  (fieldValue entries field).elim .null .bulk

/-- Check every requested binding against the same original hash. -/
def Condition.allows (condition : Condition) (entries requested : List Field) : Bool :=
  match condition with
  | .unconditional => true
  | .fnx => requested.all fun entry => (fieldValue entries entry.1).isNone
  | .fxx => requested.all fun entry => (fieldValue entries entry.1).isSome

/-- Each slot observes the deletions at earlier positions in request order. -/
def deletionSlots (entries : List Field) (fields : List Bytes) : List Reply :=
  fields.mapIdx fun index field =>
    if (fields.take index).contains field then .null else fieldReply entries field

/-- Standalone primary on the same finite logical store as the basic hash
handlers. No key or field has a deadline. KEEPTTL is admitted for HSETEX because
there is no deadline to retain. HGETEX admits no expiry option. A successful
HSETEX uses the existing HMSET update, including last-write-wins for duplicate
fields. HGETDEL uses the existing HDEL update, including removal of the last
field's key. -/
def execute (store : Store) : Command → Except Error (Reply × Store)
  | .hgetdel key first more => do
    let entries ← lookup store key
    (Hash.execute store (.hdel key first more)).map fun (_, next) =>
      (.array (deletionSlots entries (first :: more)), next)
  | .hgetex key first more => do
    let entries ← lookup store key
    return (.array ((first :: more).map (fieldReply entries)), store)
  | .hsetex key condition _ first more => do
    let entries ← lookup store key
    if condition.allows entries (first :: more) then
      (Hash.execute store (.hmset key first more)).map fun (_, next) => (.integer 1, next)
    else
      return (.integer 0, store)

def step (store : Store) (command : Command) : Response × Store :=
  match execute store command with
  | .error err => (.error err, store)
  | .ok (reply, next) => (.ok reply, next)

def atomic : State.Atomic Store Command Response := State.Atomic.ofFun step

abbrev Request := Sum Sequential.RequestWithHash Command

/-- Combine the existing sequential data handlers with the counted hash forms. -/
def atomicWithCounted (limits : Limits) : State.Atomic Store Request Response :=
  Sequential.sumAtomic (Sequential.atomicWithHash limits) atomic

end Silmaril.Servers.Redis.Data.Hash.Counted
