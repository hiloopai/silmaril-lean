module

public import Silmaril.Servers.Redis.Data.SortedSets.ScoreObservation.Defs

public section

namespace Silmaril.Servers.Redis.Data.SortedSets

structure AddOptions where
  nx : Bool := false
  xx : Bool := false
  ch : Bool := false
  gt : Bool := false
  lt : Bool := false
  incr : Bool := false
  deriving DecidableEq, Repr

structure ScoreBound where
  score : Score
  exclusive : Bool := false
  deriving DecidableEq, Repr

/-- `REV` reverses both score and member order. In score mode the arguments
are in command order, with the upper bound first under `REV`. -/
inductive Range where
  | rank (start stop : Int)
  | score (first last : ScoreBound)
  deriving DecidableEq, Repr

/-- Decoded forms. ZADD takes binary64 bits and validates the whole batch
before lookup. Score bounds are already admitted. Rank endpoints are
mathematical integers before the handler's signed 64-bit check. -/
inductive Command where
  | zadd (key : Key) (options : AddOptions) (first : UInt64 × Bytes) (more : List (UInt64 × Bytes))
  | zcard (key : Key)
  | zscore (key : Key) (member : Bytes)
  | zmscore (key : Key) (member : Bytes) (more : List Bytes)
  | zrank (key : Key) (member : Bytes) (withScore : Bool)
  | zrevrank (key : Key) (member : Bytes) (withScore : Bool)
  | zrem (key : Key) (member : Bytes) (more : List Bytes)
  | zcount (key : Key) (min max : ScoreBound)
  | zrange (key : Key) (range : Range) (rev withScores : Bool)
  deriving DecidableEq, Repr

private abbrev Members := {es : List Entry // (es.map Entry.member).Nodup}

private def read (store : Store) (key : Key) : Except Error Members :=
  match store key with
  | none => .ok ⟨[], .nil⟩
  | some (.sortedSet value) => .ok ⟨value.entries, value.unique⟩
  | some _ => .error .wrongType

private def write (store : Store) (key : Key) (members : Members) : Store :=
  if h : members.val = [] then store.write key none
  else store.write key (some (.sortedSet ⟨members.val, h, members.property⟩))

private def find (entries : List Entry) (member : Bytes) : Option Entry :=
  entries.find? (fun entry => entry.member == member)

private def filter (members : Members) (keep : Entry → Bool) : Members :=
  ⟨members.val.filter keep, List.Nodup.sublist (List.filter_sublist.map _) members.property⟩

private def insert (members : Members) (entry : Entry) : Members :=
  let rest := filter members (fun old => old.member != entry.member)
  ⟨entry :: rest.val, List.nodup_cons.mpr ⟨by
    simp [rest, filter], rest.property⟩⟩

private def before (a b : Entry) : Bool :=
  a.score.less b.score || (a.score == b.score && a.member.lex b.member)

private def ordered (entries : List Entry) (rev : Bool) : List Entry :=
  let sorted := entries.mergeSort (fun a b => !before b a)
  if rev then sorted.reverse else sorted

private def inRange (min max : ScoreBound) (entry : Entry) : Bool :=
  let s := entry.score
  (min.score.less s || (!min.exclusive && s == min.score)) &&
    (s.less max.score || (!max.exclusive && s == max.score))

private def rankRange (entries : List Entry) (start stop : Int) : List Entry :=
  let length : Int := entries.length
  let resolve (index : Int) := if index < 0 then length + index else index
  let first := (resolve start).toNat
  let last := min (resolve stop) (length - 1)
  (entries.drop first).take (last - (first : Int) + 1).toNat

def readScore (store : Store) (key : Key) (member : Bytes) : Except Error (Option Score) := do
  let members ← read store key
  return (find members.val member).map Entry.score

def readScores (store : Store) (key : Key) (members : List Bytes) : Except Error (List (Option Score)) := do
  let entries ← read store key
  return members.map fun member => (find entries.val member).map Entry.score

/-- WITHSCORES observes ordered member/score pairs. RESP2 flattening and
RESP3's nested array framing belong to the wire observation. -/
private def rangeReply (entries : List Entry) (withScores : Bool) : Reply :=
  .array (entries.map fun e =>
    if withScores then .array [.bulk e.member, .score e.score] else .bulk e.member)

private def rank (store : Store) (key : Key) (member : Bytes) (rev withScore : Bool) :
    Except Error Reply := do
  let members ← read store key
  match find members.val member with
  | none => return if withScore then .nullArray else .null
  | some entry =>
    let position := members.val.countP (fun e => if rev then before entry e else before e entry)
    let index := Reply.integer position
    return if withScore then .array [index, .score entry.score] else index

private def checkOptions (options : AddOptions) (multiple : Bool) : Except Error Unit := do
  if options.nx && options.xx then throw .zaddNXAndXX
  if (options.nx && (options.gt || options.lt)) || (options.gt && options.lt) then
    throw .zaddNXGTOrLT
  if options.incr && multiple then throw .zaddIncrArity

private structure AddResult where
  members : Members
  added : Nat := 0
  updated : Nat := 0
  resultScore : Option Score := none

private def addOne (opts : AddOptions) (state : AddResult) (entry : Entry) : Except Error AddResult :=
  match find state.members.val entry.member with
  | none => do
    if opts.xx then return state
    return { state with
      members := insert state.members entry, added := state.added + 1, resultScore := some entry.score }
  | some old => do
    if opts.nx then return state
    let score ← if opts.incr then (entry.score.add? old.score).elim (.error .nanScoreResult) pure
      else pure entry.score
    if (opts.gt && !old.score.less score) || (opts.lt && !score.less old.score) then return state
    if score == old.score then return { state with resultScore := some score }
    return { state with
      members := insert state.members { entry with score }, updated := state.updated + 1,
      resultScore := some score }

private def add (store : Store) (key : Key) (opts : AddOptions)
    (first : UInt64 × Bytes) (more : List (UInt64 × Bytes)) : Except Error (Reply × Store) := do
  checkOptions opts (!more.isEmpty)
  let entries ← (first :: more).mapM fun (bits, member) => do
    let score ← (Score.ofBits? bits).elim (.error .invalidScore) pure
    pure (⟨member, score⟩ : Entry)
  let members ← read store key
  let result ← entries.foldlM (addOne opts) { members }
  let changed := result.added + result.updated
  let reply := if opts.incr then result.resultScore.elim .null .score
    else .integer (if opts.ch then changed else result.added)
  return (reply, if changed == 0 then store else write store key result.members)

/-- Admitted standalone-primary requests in a finite LP64 database, with
representable counts and no expiry, eviction, allocation failure, or external
mutation. Replies and state observe scores as binary64 values modulo zero sign. -/
def execute (store : Store) : Command → Except Error (Reply × Store)
  | .zadd key options first more => add store key options first more
  | .zcard key => do
    let members ← read store key
    return (.integer members.val.length, store)
  | .zscore key member => do
    let score ← readScore store key member
    return ((ScoreObservation.single score).reply, store)
  | .zmscore key member more => do
    let scores ← readScores store key (member :: more)
    return ((ScoreObservation.multiple scores).reply, store)
  | .zrank key member withScore => do
    return (← rank store key member false withScore, store)
  | .zrevrank key member withScore => do
    return (← rank store key member true withScore, store)
  | .zrem key member more => do
    let members ← read store key
    let remaining := filter members (fun e => !(member :: more).contains e.member)
    let removed := members.val.length - remaining.val.length
    return (.integer removed, if removed == 0 then store else write store key remaining)
  | .zcount key min max => do
    let members ← read store key
    return (.integer (members.val.countP (inRange min max)), store)
  | .zrange key range rev withScores => do
    let entries ← match range with
      | .rank start stop => do
        checkInteger start
        checkInteger stop
        let members ← read store key
        pure (rankRange (ordered members.val rev) start stop)
      | .score first last => do
        let members ← read store key
        let (min, max) := if rev then (last, first) else (first, last)
        pure (ordered (members.val.filter (inRange min max)) rev)
    return (rangeReply entries withScores, store)

def step (store : Store) (command : Command) : Response × Store :=
  match execute store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

def atomic : State.Atomic Store Command Response :=
  State.Atomic.ofFun step

end Silmaril.Servers.Redis.Data.SortedSets

end
