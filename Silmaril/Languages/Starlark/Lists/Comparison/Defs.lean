module

public import Silmaril.Languages.Starlark.Lists.BinaryMembership.Defs
public import Silmaril.Languages.Starlark.Lists.BinaryOrder.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Range.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Defs
public import Init.Data.String.Search

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Comparison

/-- A scan returns the first decisive Boolean or error. Exhaustion returns the
opposite Boolean. -/
def scan {α : Type} (test : α → Except Error Bool) (decisive : Bool) :
    List α → Except Error Bool
  | [] => .ok (!decisive)
  | item :: rest =>
    match test item with
    | .error error => .error error
    | .ok flag => if flag = decisive then .ok flag else scan test decisive rest

/-- The first comparison starts with the pinned Go default. Each paired
field consumes one level. Membership starts a fresh comparison per element. -/
def defaultDepth : Nat := 10

inductive SequenceKind where
  | list | tuple

def SequenceKind.locate : Value → Option (SequenceKind × Address)
  | .list address => some (.list, address)
  | .tuple address => some (.tuple, address)
  | _ => none

inductive MembershipTarget where
  | sequence (kind : SequenceKind) (address : Address)
  | dictionary (address : Address)
  | set (address : Address)
  | string (text : String)
  | rawString (bytes : Array UInt8)
  | bytes (payload : Array UInt8)
  | range (span : RangeValue)
  | unsupported

def MembershipTarget.ofValue : Value → MembershipTarget
  | .dict address => .dictionary address
  | .set address => .set address
  | .string text => .string text
  | .rawString raw => .rawString raw.bytes
  | .bytes payload => .bytes payload
  | .range span => .range span
  | value =>
    match SequenceKind.locate value with
    | some (kind, address) => .sequence kind address
    | none => .unsupported

/-- Read the live elements of a reached sequence. Tuple key caches and list
mutation guards are irrelevant to this read. -/
def SequenceKind.elements (kind : SequenceKind) (heap : Heap) (address : Address) : Except Error (List Value) :=
  match kind with
  | .tuple => heap.tupleFields address
  | .list =>
    match heap[address]? with
    | none => .error (.danglingAddress address)
    | some ⟨.list fields, _⟩ => .ok fields
    | some _ => .error (.wrongCellKind address)

/-- Classify the operands by type without reading heap cells. -/
inductive Pair where
  | scalars (left right : Starlark.Value)
  | strings (left right : String)
  | byteStrings (left right : Array UInt8)
  | sequences (kind : SequenceKind) (left right : Address)
  | dictionaries (left right : Address)
  | moduleIdentities (left right : Address)
  | different
  | unsupported

def Pair.ofValues : Value → Value → Pair
  | .builtin (.boundSearch a _ _), .builtin (.boundSearch b _ _) => .moduleIdentities a b
  | .builtin (.boundSearch ..), _ | _, .builtin (.boundSearch ..) => .different
  | .moduleObj a, .moduleObj b => .moduleIdentities a b
  | .moduleObj _, _ | _, .moduleObj _ => .different
  | .bytesElems a, .bytesElems b => .byteStrings a b
  | .bytesElems _, _ | _, .bytesElems _ => .different
  | .bytes _, _ | _, .bytes _ => .unsupported
  | .scalar a, .scalar b => .scalars a b
  | .string a, .string b => .strings a b
  | .rawString a, .rawString b => .byteStrings a.bytes b.bytes
  | .stringElems a, .stringElems b | .stringElemOrds a, .stringElemOrds b => .byteStrings a b
  | .stringCodepoints left a, .stringCodepoints right b =>
    if left = right then .byteStrings a b else .different
  | .stringCodepoints _ _, _ | _, .stringCodepoints _ _
  | .stringElemOrds _, _ | _, .stringElemOrds _ => .different
  | .tuple a, .tuple b => .sequences .tuple a b
  | .list a, .list b => .sequences .list a b
  | .dict a, .dict b => .dictionaries a b
  | .scalar _, .string _ | .string _, .scalar _
  | .scalar _, .tuple _ | .tuple _, .scalar _
  | .string _, .tuple _ | .tuple _, .string _ => .different
  | .list _, .scalar _ | .scalar _, .list _
  | .list _, .string _ | .string _, .list _
  | .list _, .tuple _ | .tuple _, .list _ => .different
  | .dict _, .scalar _ | .scalar _, .dict _
  | .dict _, .string _ | .string _, .dict _
  | .dict _, .list _ | .list _, .dict _
  | .dict _, .tuple _ | .tuple _, .dict _ => .different
  | .rawString _, .scalar _ | .scalar _, .rawString _
  | .rawString _, .string _ | .string _, .rawString _
  | .rawString _, .list _ | .list _, .rawString _
  | .rawString _, .tuple _ | .tuple _, .rawString _
  | .rawString _, .dict _ | .dict _, .rawString _
  | .rawString _, .stringElems _ | .stringElems _, .rawString _
  | .stringElems _, .scalar _ | .scalar _, .stringElems _
  | .stringElems _, .string _ | .string _, .stringElems _
  | .stringElems _, .list _ | .list _, .stringElems _
  | .stringElems _, .tuple _ | .tuple _, .stringElems _
  | .stringElems _, .dict _ | .dict _, .stringElems _ => .different
  | _, _ => .unsupported

/-- The Boolean read by scalar `==`, including exact mixed numeric comparison. -/
def scalarEqual (left right : Starlark.Value) : Bool :=
  match left.orderedCompare right with
  | some order => order == .eq
  | none => left.isNone && right.isNone

/-- Read a live dictionary's entries in insertion order. -/
def dictionaryEntries (heap : Heap) (address : Address) : Except Error (List Entry) :=
  match heap[address]? with
  | none => .error (.danglingAddress address)
  | some ⟨.dict entries, _⟩ => .ok entries
  | some _ => .error (.wrongCellKind address)

/-- Canonical lookup uses the same validation and key-code search as indexing.
A miss has its own result, separate from a reached error. -/
def lookupDictionary (heap : Heap) (address : Address) (key : Value) : Except Error (Option Entry) := do
  let entries ← dictionaryEntries heap address
  let code ← ({ heap := heap } : State).keyOf key
  pure (findEntry code entries)

/-- Search supplied candidates in order, stopping at the first hit or error. -/
def probe {α : Type} (test : α → Except Error Bool) : List α → Except Error (Option α)
  | [] => .ok none
  | candidate :: later =>
    match test candidate with
    | .error error => .error error
    | .ok true => .ok (some candidate)
    | .ok false => probe test later

/-- Go's mapping membership and dictionary equality project a failed lookup
to the same observation as a miss. -/
def lookupOrMiss {α : Type} : Except Error (Option α) → Option α
  | .ok found => found
  | .error _ => none

/-- Each canonical key code names at most one entry of a dictionary table. -/
def UniqueKeyCodes (entries : List Entry) : Prop :=
  entries.Pairwise fun left right => left.keyCode ≠ right.keyCode

/-- Select by the established cached key encoding, then compare the reached
values. An absent key is decisive without evaluating a value pair. -/
def compareEntry (equal : Value → Value → Except Error Bool) (right : List Entry)
    (left : Entry) : Except Error Bool :=
  match findEntry left.keyCode right with
  | none => .ok false
  | some entry => equal left.value entry.value

/-- Both cells are read left to right, even for an address compared with
itself. Length mismatch skips the fields. Budget exhaustion terminates any
reached cycle. -/
def equalAt (heap : Heap) : Nat → Value → Value → Except Error Bool
  | 0, _, _ => .error .comparisonDepth
  | depth + 1, left, right =>
    match Pair.ofValues left right with
    | .scalars a b => .ok (scalarEqual a b)
    | .strings a b => .ok (decide (a = b))
    | .byteStrings a b => .ok (decide (a = b))
    | .moduleIdentities a b => .ok (decide (a = b))
    | .different => .ok false
    | .unsupported => .error (.comparisonType left right)
    | .sequences kind a b => do
      let xs ← kind.elements heap a
      let ys ← kind.elements heap b
      if xs.length = ys.length then
        scan (fun pair => equalAt heap depth pair.1 pair.2) false (xs.zip ys)
      else pure false
    | .dictionaries a b => do
      let xs ← dictionaryEntries heap a
      let ys ← dictionaryEntries heap b
      if xs.length = ys.length then
        scan (compareEntry (equalAt heap depth) ys) false xs
      else pure false

/-- Probe a supplied candidate order with a fresh full comparison per key.
The caller supplies the candidates selected by the table's hash and bucket rules. -/
def probeKeys (heap : Heap) (depth : Nat) (key : Value) (candidates : List Entry) :
    Except Error (Option Entry) :=
  probe (fun entry => equalAt heap depth key entry.key) candidates

def byteStringContains (bytes : Array UInt8) (needle : Value) : Except Error Bool :=
  match needle.stringBytes? with
  | some fragment => .ok (decide (fragment.toList <:+: bytes.toList))
  | none => .error (.stringMembershipNeedle needle)

def stringContains (text : String) : Value → Except Error Bool
  | .string needle => .ok (text.contains needle)
  | needle => byteStringContains text.toUTF8.data needle

/-- Range members are integers. A binary64 needle can match only by exact
numeric equality with such an integer. -/
def rangeContains (span : RangeValue) : Value → Except Error Bool
  | .scalar (.int value) => .ok (span.contains value)
  | .scalar (.float bits) => .ok ((Binary64.decode bits).exactInt?.any span.contains)
  | needle => .error (.rangeMembershipNeedle needle)

/-- Lists and tuples scan their elements. Dictionaries retain checked key
errors. Sets query the bounded scalar snapshot. Text, bytes and ranges use
their separate value-level membership operations. -/
def containsAt (heap : Heap) (depth : Nat) (needle target : Value) : Except Error Bool :=
  match MembershipTarget.ofValue target with
  | .sequence kind address => do
    let fields ← kind.elements heap address
    scan (fun field => equalAt heap depth field needle) true fields
  | .dictionary address => Option.isSome <$> lookupDictionary heap address needle
  | .set address => GoSet.Snapshot.contains heap address needle
  | .string text => stringContains text needle
  | .rawString bytes => byteStringContains bytes needle
  | .bytes payload => BinaryMembership.contains payload needle
  | .range span => rangeContains span needle
  | .unsupported => .error (.membershipTarget target)

/-- Scalar order shares the exact numeric and Boolean comparator. Strings
use lexicographic order in the well-formed UTF-8 profile. -/
def ordered (op : OrderOp) (left right : Value) : Except Error Bool :=
  match left, right with
  | .scalar a, .scalar b =>
    match a.orderedCompare b with
    | some order => .ok (op.test order)
    | none => .error (.comparisonType left right)
  | .string a, .string b => .ok (op.test (compare a b))
  | .rawString a, .rawString b => .ok (op.test (compare a.bytes.toList b.bytes.toList))
  | .rawString a, .string b => .ok (op.test (compare a.bytes.toList b.toUTF8.data.toList))
  | .string a, .rawString b => .ok (op.test (compare a.toUTF8.data.toList b.bytes.toList))
  | _, _ => .error (.comparisonType left right)

/-- Check equality along the common prefix. Only the first unequal pair uses
the requested ordering. If all paired fields are equal, length decides. -/
def lexicographic {α : Type} (op : OrderOp) (equal order : α → α → Except Error Bool) :
    List α → List α → Except Error Bool
  | [], [] => .ok (op.test .eq)
  | [], _ :: _ => .ok (op.test .lt)
  | _ :: _, [] => .ok (op.test .gt)
  | x :: xs, y :: ys =>
    match equal x y with
    | .error error => .error error
    | .ok false => order x y
    | .ok true => lexicographic op equal order xs ys

/-- Each field comparison, whether equality or ordering, uses one less
level than its containing sequence. Siblings use the same smaller budget. -/
def orderedAt (heap : Heap) (op : OrderOp) : Nat → Value → Value → Except Error Bool
  | 0, _, _ => .error .comparisonDepth
  | depth + 1, left, right =>
    match Pair.ofValues left right with
    | .sequences kind a b => do
      let xs ← kind.elements heap a
      let ys ← kind.elements heap b
      lexicographic op (equalAt heap depth) (orderedAt heap op depth) xs ys
    | _ => ordered op left right

/-- Recognize only two directly reached range operands. The recursive
comparison and key/membership profiles do not use this dispatch. -/
def rangeOperands : Value → Value → Option (RangeValue × RangeValue)
  | .range a, .range b => some (a, b)
  | _, _ => none

/-- Direct equality only: recursive comparison, collection element tests,
and key comparison do not inherit this binary equality rule. -/
def binaryEquality? (left right : Value) : Option Bool :=
  match left.bytes?, right.bytes? with
  | some a, some b => some (decide (a = b))
  | some _, none | none, some _ => some false
  | none, none => none

def equalOperands (heap : Heap) (left right : Value) : Except Error Bool :=
  match binaryEquality? left right with
  | some flag => .ok flag
  | none => match rangeOperands left right with
    | some (a, b) => .ok (a.sequenceEquals b)
    | none => equalAt heap defaultDepth left right

/-- Select two directly reached binary operands, never fields of a carrier. -/
def binaryOrderOperands : Value → Value → Option (Array UInt8 × Array UInt8)
  | .bytes a, .bytes b => some (a, b)
  | _, _ => none

/-- Direct byte order bypasses recursive order. The fallback retains all
mixed-type faults and the checked recursive comparison profile. -/
def orderedOperands (heap : Heap) (op : OrderOp) (left right : Value) : Except Error Bool :=
  match binaryOrderOperands left right with
  | some (a, b) => .ok (op.test (BinaryOrder.compareBytes a b))
  | none => orderedAt heap op defaultDepth left right

def evaluate (heap : Heap) (op : ComparisonOp) (left right : Value) : Except Error Bool :=
  match op with
  | .eq => equalOperands heap left right
  | .ne => (! ·) <$> equalOperands heap left right
  | .mem => containsAt heap defaultDepth left right
  | .notMem => (! ·) <$> containsAt heap defaultDepth left right
  | .ordered op => orderedOperands heap op left right

def finish (out : Except Error Bool) : Meaning Value :=
  fromExcept (out.map fun flag => .scalar (.bool flag))

def apply (op : ComparisonOp) (left right : Value) : Meaning Value := fun state =>
  finish (evaluate state.heap op left right) state

end Silmaril.Languages.Starlark.Lists.Comparison
