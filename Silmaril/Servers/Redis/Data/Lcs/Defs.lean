module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Lcs

/-- Decoded forms with at most one MINMATCHLEN operand, in IDX mode only.
The operand denotes a canonical decimal integer before the signed 64-bit check. -/
inductive Command where
  | base (left right : Key)
  | len (left right : Key)
  | idx (left right : Key) (minMatchLen : Option Int) (withMatchLen : Bool)
  deriving DecidableEq, Repr

/-- LCS's non-string-key error is an ERR, with a message specific to this command. -/
inductive Error where
  | nonStringKey
  | invalidMinMatchLen
  | stringTooLong
  | workspaceSizeOverflow
  | workspaceExceedsLimit
  deriving DecidableEq, Repr

/-- Zero-based inclusive bounds. -/
structure Range where
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

structure Match where
  left : Range
  right : Range
  length : Option Nat
  deriving DecidableEq, Repr

def Match.width (span : Match) : Nat := span.left.last + 1 - span.left.first

inductive Reply where
  | bulk (bytes : Bytes)
  | integer (length : Nat)
  | index (spans : List Match) (length : Nat)
  deriving DecidableEq, Repr

abbrev Response := Except Error Reply

/-- A contiguous match, storing its bytes in reverse order.
The starting offsets count from the front of the original strings. -/
structure Run where
  left : Nat
  right : Nat
  byte : UInt8
  rest : Bytes
  deriving DecidableEq, Repr

abbrev Alignment := List Run

def Run.size (run : Run) : Nat := run.rest.length + 1

def Run.toMatch (run : Run) (withMatchLen : Bool) : Match :=
  ⟨⟨run.left, run.left + run.rest.length⟩, ⟨run.right, run.right + run.rest.length⟩,
    if withMatchLen then some run.size else none⟩

/-- Runs and their bytes both go from the end toward the start of the inputs. -/
def reversedBytes (alignment : Alignment) : Bytes :=
  alignment.flatMap fun run => run.byte :: run.rest

def matched (left right : Nat) (byte : UInt8) (alignment : Alignment) : Alignment :=
  match alignment with
  | [] => [⟨left, right, byte, []⟩]
  | run :: earlier =>
    if run.left + run.size = left ∧ run.right + run.size = right then
      {run with byte, rest := run.byte :: run.rest} :: earlier
    else ⟨left, right, byte, []⟩ :: alignment

/-- At unequal final bytes, a tie drops the final byte of the second input.
At equal final bytes, take the diagonal even when another optimum exists. -/
def cell (left right : Nat) (a b : UInt8) (dropLeft diagonal dropRight : Alignment) :
    Alignment :=
  if a = b then matched left right a diagonal
  else if (reversedBytes dropLeft).length > (reversedBytes dropRight).length then dropLeft
  else dropRight

/-- The recurrence on reversed prefixes, used to state and prove the specification. -/
def bestRev : Bytes → Bytes → Alignment
  | [], _ | _, [] => []
  | a :: as, b :: bs =>
    cell as.length bs.length a b
      (bestRev as (b :: bs)) (bestRev as bs) (bestRev (a :: as) bs)
termination_by as bs => as.length + bs.length

/-- Extend a row of results for all suffixes of the reversed second input. -/
def extendRow (left : Nat) (a : UInt8) : Bytes → List Alignment → List Alignment
  | b :: bs, above :: diagonal :: earlier =>
    let row := extendRow left a bs (diagonal :: earlier)
    cell left bs.length a b above diagonal (row.headD []) :: row
  | _, _ => [[]]

/-- Dynamic programming by rows. Each suffix of the reversed second input corresponds
to one prefix of the original second input, including the empty prefix. -/
def rows (right : Bytes) : Bytes → List Alignment
  | [] => List.replicate (right.length + 1) []
  | a :: as => extendRow as.length a right (rows right as)

/-- The exact selected alignment, in descending order of offsets in both inputs. -/
def align (left right : Bytes) : Alignment :=
  (rows right.reverse left.reverse).headD []

def witness (left right : Bytes) : Bytes := (reversedBytes (align left right)).reverse

def length (left right : Bytes) : Nat := (reversedBytes (align left right)).length

def index (alignment : Alignment) (minMatchLen : Nat) (withMatchLen : Bool) : List Match :=
  (alignment.filter fun run => minMatchLen ≤ run.size).map (·.toMatch withMatchLen)

/-- A maximal common subsequence in the usual (forward) byte order. -/
def IsLcs (left right common : Bytes) : Prop :=
  common.Sublist left ∧ common.Sublist right ∧
    ∀ other : Bytes, other.Sublist left → other.Sublist right → other.length ≤ common.length

/-- Spans fit in exclusive bounds. Each earlier span is strictly before the next
in both inputs, with at least one skipped byte between runs in at least one input. -/
def RunsFit (leftBound rightBound : Nat) : Alignment → Prop
  | [] => True
  | run :: earlier =>
    run.left + run.size ≤ leftBound ∧ run.right + run.size ≤ rightBound ∧
    (match earlier with
     | [] => True
     | prev :: _ => prev.left + prev.size < run.left ∨ prev.right + prev.size < run.right) ∧
    RunsFit run.left run.right earlier

/-- Reported spans are in bounds, ordered and nonoverlapping in both inputs,
with equal positive widths and the requested optional match length. -/
def MatchesFit (withMatchLen : Bool) (minimum leftBound rightBound : Nat) :
    List Match → Prop
  | [] => True
  | span :: earlier =>
    span.left.first ≤ span.left.last ∧ span.left.last < leftBound ∧
    span.right.first ≤ span.right.last ∧ span.right.last < rightBound ∧
    span.left.last - span.left.first = span.right.last - span.right.first ∧
    minimum ≤ span.width ∧
    span.length = (if withMatchLen then some span.width else none) ∧
    MatchesFit withMatchLen minimum span.left.first span.right.first earlier

/-- LP64 configuration in which passing the allocation cap implies that every
linearized table index fits the source's 32-bit index arithmetic. -/
abbrev Config := { limits : Data.Limits // limits.Valid ∧ limits.maxBulkLen ≤ 4 * 2 ^ 32 }

def Config.default : Config := ⟨Data.Limits.default, by unfold Data.Limits.Valid; decide⟩

/-- Pinned source's length, allocation-size and configured workspace guards,
using natural arithmetic. Actual allocation success is a profile assumption. -/
def checkWorkspace (config : Config) (left right : Nat) : Except Error Unit :=
  if left ≥ 2 ^ 32 - 2 ∨ right ≥ 2 ^ 32 - 2 then .error .stringTooLong
  else
    let bytes := 4 * (left + 1) * (right + 1)
    if bytes ≥ 2 ^ 64 - 1 then .error .workspaceSizeOverflow
    else if bytes > config.val.maxBulkLen then .error .workspaceExceedsLimit
    else .ok ()

def readInput (store : Store) (key : Key) : Except Error Bytes :=
  match store.getString key with
  | .ok bytes => .ok (bytes.getD [])
  | .error _ => .error .nonStringKey

/-- Read the inputs before validating the decoded numeric operand, as in the handler. -/
def prepare (config : Config) (store : Store) (left right : Key)
    (minMatchLen : Option Int) : Except Error (Bytes × Bytes × Nat) := do
  let a ← readInput store left
  let b ← readInput store right
  let minimum := minMatchLen.getD 0
  match Data.checkInteger minimum with
  | .error _ => throw .invalidMinMatchLen
  | .ok () => pure ()
  checkWorkspace config a.length b.length
  return (a, b, minimum.toNat)

def reply (config : Config) (store : Store) (command : Command) : Response :=
  match command with
  | .base left right => do
    let (a, b, _) ← prepare config store left right none
    return .bulk (witness a b)
  | .len left right => do
    let (a, b, _) ← prepare config store left right none
    return .integer (length a b)
  | .idx left right minimum withMatchLen => do
    let (a, b, minimum) ← prepare config store left right minimum
    let alignment := align a b
    return .index (index alignment minimum withMatchLen) (reversedBytes alignment).length

def step (config : Config) (store : Store) (command : Command) : Response × Store :=
  (reply config store command, store)

def atomic (config : Config) : State.Atomic Store Command Response :=
  State.Atomic.ofFun (step config)

end Silmaril.Servers.Redis.Data.Lcs

end
