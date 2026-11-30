module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Lists

inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

inductive Placement where
  | before
  | after
  deriving DecidableEq, Repr

inductive PositionOption where
  | rank (value : Int)
  | count (value : Int)
  | maxLen (value : Int)
  deriving DecidableEq, Repr

inductive MoveOrder where
  | oneByOne
  | bulk
  deriving DecidableEq, Repr

inductive MoveCount where
  | upTo (count : Int) (order : MoveOrder)
  | exactly (count : Int) (order : MoveOrder)
  deriving DecidableEq, Repr

/-- Additional decoded list forms. The foundation supplies LPUSH and count-free LPOP.
Integer arguments are mathematical integers before the handler's LP64 checks.
LMPOP derives its key count from the nonempty sequence of keys. -/
inductive Command where
  | llen (key : Key)
  | lindex (key : Key) (index : Int)
  | lrange (key : Key) (start stop : Int)
  | lset (key : Key) (index : Int) (value : Bytes)
  | linsert (key : Key) (whereTo : Placement) (pivot value : Bytes)
  | lpos (key : Key) (value : Bytes) (options : List PositionOption)
  | lrem (key : Key) (count : Int) (value : Bytes)
  | ltrim (key : Key) (start stop : Int)
  | lpushx (key : Key) (value : Bytes) (more : List Bytes)
  | rpush (key : Key) (value : Bytes) (more : List Bytes)
  | rpushx (key : Key) (value : Bytes) (more : List Bytes)
  | lpop (key : Key) (count : Int)
  | rpop (key : Key) (count : Option Int)
  | lmove (source destination : Key) (fromSide toSide : Side)
  | rpoplpush (source destination : Key)
  | lmpop (key : Key) (more : List Key) (side : Side) (count : Option Int)
  | lmovem (source destination : Key) (fromSide toSide : Side) (count : Option MoveCount)
  deriving DecidableEq, Repr

private def readList (store : Store) (key : Key) : Except Error (List Bytes) :=
  match store key with
  | none => .ok []
  | some (.list head tail) => .ok (head :: tail)
  | some _ => .error .wrongType

private def writeList (store : Store) (key : Key) : List Bytes → Store
  | [] => store.write key none
  | head :: tail => store.write key (some (.list head tail))

private def bulkArray (values : List Bytes) : Reply :=
  .array (values.map .bulk)

private def resolveIndex (length : Nat) (index : Int) : Int :=
  if index < 0 then (length : Int) + index else index

private def indexWithin (length : Nat) (index : Int) : Option Nat :=
  let resolved := resolveIndex length index
  if resolved < 0 || (length : Int) ≤ resolved then none else some resolved.toNat

private def slice (values : List Bytes) (start stop : Int) : List Bytes :=
  let first := (resolveIndex values.length start).toNat
  let last := min (resolveIndex values.length stop) ((values.length : Int) - 1)
  (values.drop first).take (last - (first : Int) + 1).toNat

private def insertAt (side : Side) (block values : List Bytes) : List Bytes :=
  match side with
  | .left => block ++ values
  | .right => values ++ block

private def push (store : Store) (key : Key) (side : Side) (onlyExisting : Bool)
    (items : List Bytes) : Except Error (Reply × Store) := do
  let values ← readList store key
  if onlyExisting && values.isEmpty then return (.integer 0, store)
  let block := if side == .left then items.reverse else items
  let next := insertAt side block values
  return (.integer next.length, writeList store key next)

-- The first component is in pop order. The remainder stays in left-to-right order.
private def splitPop (side : Side) (count : Nat) (values : List Bytes) : List Bytes × List Bytes :=
  match side with
  | .left => (values.take count, values.drop count)
  | .right =>
    let remaining := values.length - count
    ((values.drop remaining).reverse, values.take remaining)

private def checkCount (value : Int) (min : Int) (error : Error) : Except Error Unit :=
  if value < min || 2 ^ 63 ≤ value then .error error else .ok ()

-- LPOS RANK and LREM count must also have a representable absolute value.
private def checkMagnitude (value : Int) : Except Error Unit := do
  checkInteger value
  if value == -(2 ^ 63) then throw .signedMagnitudeOutOfRange

private def pop (store : Store) (key : Key) (side : Side) (count : Option Int) :
    Except Error (Reply × Store) := do
  for n in count do
    checkCount n 0 .nonnegativeRequired
  let values ← readList store key
  if values.isEmpty then
    return (if count.isSome then .nullArray else .null, store)
  if count == some 0 then return (.array [], store)
  let (items, remaining) := splitPop side (count.getD 1).toNat values
  let reply := if count.isSome then bulkArray items else items.head?.elim .null .bulk
  return (reply, writeList store key remaining)

private structure PositionSearch where
  rank : Int := 1
  count : Option Nat := none
  maxLen : Nat := 0

private def PositionSearch.setOption (search : PositionSearch) :
    PositionOption → Except Error PositionSearch
  | .rank value => do
    checkMagnitude value
    if value == 0 then throw .zeroRank
    return { search with rank := value }
  | .count value => do
    checkCount value 0 .invalidPositionCount
    return { search with count := some value.toNat }
  | .maxLen value => do
    checkCount value 0 .invalidMaxLen
    return { search with maxLen := value.toNat }

private def positionReply (values : List Bytes) (value : Bytes) (search : PositionSearch) : Reply :=
  let indexed := values.zipIdx
  let ordered := if search.rank < 0 then indexed.reverse else indexed
  let scanned := if search.maxLen == 0 then ordered else ordered.take search.maxLen
  let found := scanned.filterMap fun (item, index) => if item == value then some index else none
  let chosen := found.drop (search.rank.natAbs - 1)
  let indexReply (index : Nat) : Reply := .integer index
  match search.count with
  | none => chosen.head?.elim .null indexReply
  | some 0 => .array (chosen.map indexReply)
  | some count => .array ((chosen.take count).map indexReply)

private def removeMatches (value : Bytes) : Nat → List Bytes → List Bytes
  | 0, values => values
  | _ + 1, [] => []
  | n + 1, item :: rest =>
    if item == value then removeMatches value n rest
    else item :: removeMatches value (n + 1) rest

private def popFirst (store : Store) (side : Side) (count : Nat) :
    List Key → Except Error (Reply × Store)
  | [] => .ok (.nullArray, store)
  | key :: rest => do
    let values ← readList store key
    if values.isEmpty then popFirst store side count rest
    else
      let (items, remaining) := splitPop side count values
      return (.array [.bulk key, bulkArray items], writeList store key remaining)

/-- The returned block has its left-to-right order in the destination.
An empty block means the source was missing or an exact move could not be satisfied. -/
private def move (store : Store) (source destination : Key) (fromSide toSide : Side)
    (count : Nat) (exact : Bool) (order : MoveOrder) : Except Error (List Bytes × Store) := do
  let values ← readList store source
  if values.isEmpty || (exact && values.length < count) then return ([], store)
  let target ← readList store destination
  let (popped, remaining) := splitPop fromSide count values
  let reverse : Bool := match order with
    | .oneByOne => toSide == .left
    | .bulk => fromSide == .right
  let block := if reverse then popped.reverse else popped
  if source == destination then
    return (block, writeList store source (insertAt toSide block remaining))
  else
    let next := writeList store source remaining
    return (block, writeList next destination (insertAt toSide block target))

private def moveOne (store : Store) (source destination : Key) (fromSide toSide : Side) :
    Except Error (Reply × Store) := do
  let (block, next) ← move store source destination fromSide toSide 1 false .bulk
  return (block.head?.elim .null .bulk, next)

/-- List handlers for the single-database profile of `Data.execute`.
As with the foundation, dispatch and transport have admitted the request. -/
@[no_expose] def execute (store : Store) : Command → Except Error (Reply × Store)
  | .llen key => do
    let values ← readList store key
    return (.integer values.length, store)
  | .lindex key index => do
    let values ← readList store key
    if values.isEmpty then return (.null, store)
    checkInteger index
    let item := (indexWithin values.length index).bind (fun i => values[i]?)
    return (item.elim .null .bulk, store)
  | .lrange key start stop => do
    checkInteger start
    checkInteger stop
    let values ← readList store key
    return (bulkArray (slice values start stop), store)
  | .lset key index value => do
    let values ← readList store key
    if values.isEmpty then throw .noSuchKey
    checkInteger index
    let some i := indexWithin values.length index | throw .indexOutOfRange
    return (.ok, writeList store key (values.set i value))
  | .linsert key whereTo pivot value => do
    let values ← readList store key
    if values.isEmpty then return (.integer 0, store)
    let some i := values.findIdx? (· == pivot) | return (.integer (-1), store)
    let offset := if whereTo == .before then i else i + 1
    let next := values.take offset ++ value :: values.drop offset
    return (.integer next.length, writeList store key next)
  | .lpos key value options => do
    let search ← options.foldlM PositionSearch.setOption {}
    let values ← readList store key
    return (positionReply values value search, store)
  | .lrem key count value => do
    checkMagnitude count
    let values ← readList store key
    let ordered := if count < 0 then values.reverse else values
    let limit := if count == 0 then values.length else count.natAbs
    let kept := removeMatches value limit ordered
    let removed := values.length - kept.length
    if removed == 0 then return (.integer 0, store)
    let remaining := if count < 0 then kept.reverse else kept
    return (.integer removed, writeList store key remaining)
  | .ltrim key start stop => do
    checkInteger start
    checkInteger stop
    let values ← readList store key
    if values.isEmpty then return (.ok, store)
    return (.ok, writeList store key (slice values start stop))
  | .lpushx key value more => push store key .left true (value :: more)
  | .rpush key value more => push store key .right false (value :: more)
  | .rpushx key value more => push store key .right true (value :: more)
  | .lpop key count => pop store key .left (some count)
  | .rpop key count => pop store key .right count
  | .lmove source destination fromSide toSide => moveOne store source destination fromSide toSide
  | .rpoplpush source destination => moveOne store source destination .right .left
  | .lmpop key more side count => do
    let n := count.getD 1
    checkCount n 1 .positiveCountRequired
    popFirst store side n.toNat (key :: more)
  | .lmovem source destination fromSide toSide count => do
    let (n, exact, order) : Int × Bool × MoveOrder := match count with
      | none => (1, false, .bulk)
      | some (.upTo n order) => (n, false, order)
      | some (.exactly n order) => (n, true, order)
    checkCount n 1 .positiveCountRequired
    let (block, next) ← move store source destination fromSide toSide n.toNat exact order
    return (if block.isEmpty then .nullArray else bulkArray block, next)

/-- A mixed schedule can use the foundation commands and the additional list forms. -/
abbrev Request := Sum Data.Command Command

def step (limits : Limits) (store : Store) : Request → Response × Store
  | .inl command => Data.step limits store command
  | .inr command =>
    match execute store command with
    | .ok (reply, next) => (.ok reply, next)
    | .error reason => (.error reason, store)

def atomic (limits : Limits) : State.Atomic Store Request Response :=
  State.Atomic.ofFun (step limits)

abbrev run (limits : Limits) := Redis.runSchedule (step limits)

end Silmaril.Servers.Redis.Data.Lists

end
