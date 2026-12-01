module

import Lean.Data.Json.FromToJson
import Silmaril.Servers.Redis.WireExec.SortedScores.Checks
meta import Silmaril.Servers.Redis.WireExec.SortedScores.Checks

open Lean (Json toJson)
open Silmaril.Servers.Redis
open Data.SortedSets (Entry SortedSet)
open ListArgv (ascii)
open WireExec.SortedScores (probeControls probeOperations probeStores)
open WireHistory.SortedScores (Response response)

private def octets (bytes : Bytes) : Json := toJson (bytes.map UInt8.toNat)
private def bulk (bytes : Bytes) : Json := Json.mkObj [("bulk", octets bytes)]
private def scoreJson (value : Data.SortedSets.Score) : Json :=
  Json.mkObj [("binary64", toJson value.bits.toNat)]

private def replyJson : Data.Reply → Except String Json
  | .null => .ok .null
  | .integer value => .ok (toJson value)
  | .bulk bytes => .ok (bulk bytes)
  | .score score => .ok (scoreJson score)
  | .array items => do return toJson (← items.attach.mapM fun ⟨item, _⟩ => replyJson item)
  | reply => .error s!"unexpected fixture reply {repr reply}"

private def responseJson : Response → Except String Json
  | .ok reply => replyJson reply
  | .error (.inl (.inherited (.inherited .wrongType))) =>
    .ok (Json.mkObj [("error", .str "WRONGTYPE Operation against a key holding the wrong kind of value")])
  | .error error => .error s!"unexpected fixture error {repr error}"

private def valueJson : Option Data.Value → Except String Json
  | none => .ok .null
  | some (.string bytes) => .ok (Json.mkObj [("string", octets bytes)])
  | some (.memberSet value) => .ok (Json.mkObj [("set", toJson (value.members.map octets))])
  | some (.sortedSet value) =>
    .ok (Json.mkObj [("sortedSet", toJson (value.entries.map fun entry => [bulk entry.member, scoreJson entry.score]))])
  | some _ => .error "unexpected fixture value type"

private def storeJson (rows : List (Key × Option Data.Value)) : Except String Json := do
  return toJson (← rows.mapM fun (key, value) => do return [octets key, ← valueJson value])

private def mixed (chooseB : Bool) : Except String Json := do
  let (multi, exec) := probeControls
  let (frames, replies) := (probeOperations chooseB).unzip
  return Json.mkObj [("multi", octets multi), ("exec", octets exec), ("frames", toJson (frames.map octets)),
    ("replies", toJson (← replies.mapM responseJson)), ("stores", toJson (← (probeStores chooseB).mapM storeJson))]

private def key : Key := [0, 255, 13, 10]
private def missing := ascii "ghost"
private def wrong := ascii "wrong"
private def binary : Bytes := [13, 0, 255, 10]

-- Each element supplies canonical typed bits directly, independently of Redis's setup literals.
private def entries : List Entry :=
  [⟨ascii "negInf", ⟨0xfff0000000000000, by decide, by decide⟩⟩,
   ⟨ascii "negMax", ⟨0xffefffffffffffff, by decide, by decide⟩⟩,
   ⟨ascii "negTwo53", ⟨0xc340000000000000, by decide, by decide⟩⟩,
   ⟨ascii "negSub", ⟨0x8000000000000001, by decide, by decide⟩⟩,
   ⟨ascii "negZero", ⟨0, by decide, by decide⟩⟩,
   ⟨[], ⟨0, by decide, by decide⟩⟩,
   ⟨ascii "minSub", ⟨0x0000000000000001, by decide, by decide⟩⟩,
   ⟨ascii "minNormal", ⟨0x0010000000000000, by decide, by decide⟩⟩,
   ⟨binary, ⟨0x3fb999999999999a, by decide, by decide⟩⟩,
   ⟨ascii "adjacent", ⟨0x3fb999999999999b, by decide, by decide⟩⟩,
   ⟨ascii "two53", ⟨0x4340000000000000, by decide, by decide⟩⟩,
   ⟨ascii "max", ⟨0x7fefffffffffffff, by decide, by decide⟩⟩,
   ⟨ascii "inf", ⟨0x7ff0000000000000, by decide, by decide⟩⟩]

private def seeded : SortedSet := ⟨entries, by decide, by decide⟩
private def store : Data.Store :=
  ((Data.Store.empty.setString wrong [0, 255]).write key (some (.sortedSet seeded))).write []
    (some (.sortedSet seeded))

private def zscore := ascii "zScOrE"
private def zmscore := ascii "zMsCoRe"

private def commands : List (List Bytes × Data.SortedSets.Command) :=
  let single := fun (k : Key) (m : Bytes) => ([zscore, k, m], Data.SortedSets.Command.zscore k m)
  let many := fun (k : Key) (m : Bytes) (rest : List Bytes) =>
    (zmscore :: k :: m :: rest, Data.SortedSets.Command.zmscore k m rest)
  let members := [ascii "minSub", missing, binary, [], ascii "negZero"]
  entries.map (fun entry => single key entry.member) ++
    [single key missing, single missing [], single [] binary, single wrong binary,
      many missing [] [missing, [], missing], many wrong [] [missing], many [] [] [],
      many key binary (missing :: entries.map Entry.member)] ++
    ([15, 16, 17, 32, 33] : List Nat).map (fun n => many key binary ((List.replicate 7 members).flatten.take (n - 1)))

private def line (text : String) : Bytes := ascii (text ++ "\r\n")

private def quoted (word : Bytes) : Bytes :=
  let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
  [0x22] ++ word.flatMap (fun b => [0x5c, 0x78, hex (b / 16), hex (b % 16)]) ++ [0x22]

private def frame (inline : Bool) (argv : List Bytes) : Bytes :=
  if inline then List.intercalate [0x20] (argv.map quoted) ++ line ""
  else line s!"*{argv.length}" ++ argv.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private def config : Data.Lcs.Config := ⟨⟨1048576⟩, by unfold Data.Limits.Valid; decide⟩

private def rejected : List (String × List Bytes) :=
  [("single-keyless", [zscore]), ("single-memberless", [zscore, key]),
   ("single-extra", [zscore, key, [], []]), ("multiple-keyless", [zmscore]),
   ("multiple-memberless", [zmscore, key]), ("single-suffix", [zscore ++ [0], key, []]),
   ("multiple-suffix", [zmscore ++ [0], key, []]), ("zcount", [ascii "ZCOUNT", key, ascii "-inf", ascii "+inf"]),
   ("zadd", [ascii "ZADD", key, ascii "+inf", []])]

private def boundaries (inline : Bool) : Except String Json := do
  let frames := commands.map (frame inline ∘ Prod.fst)
  let expected := commands.map (WireHistory.SortedScores.ofSortedSet ∘ Prod.snd)
  let slots := frames.mapIdx fun i _ => (⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩ : WireHistory.Slot)
  let body := frames.flatten
  let multi := frame inline [ascii "MULTI"]
  let exec := frame inline [ascii "EXEC"]
  let log : WireExec.ClientLog := ⟨0, multi ++ body ++ exec,
    .transaction [] ⟨5, 0, 1⟩ slots ⟨9, 2 + 2 * slots.length, 3 + 2 * slots.length⟩ []⟩
  let some plain := WireHistory.SortedScores.decodeLog config 0 body slots
    | throw "unbatched boundary corpus rejected"
  let some ⟨[], some batch, []⟩ := WireExec.SortedScores.decodeClient config log
    | throw "clean EXEC boundary corpus rejected"
  let metadata := fun (call : Invocation WireHistory.SortedScores.Request) =>
    (call.id, call.invoked, call.returned)
  let expectedSlots := slots.map fun slot => (slot.id, slot.invoked, slot.returned)
  unless plain.map Invocation.command == expected && batch.fifo == expected &&
      plain.map metadata == expectedSlots && batch.queued.map metadata == expectedSlots do
    throw "boundary corpus dispatch or FIFO mismatch"
  let snapshot := fun (s : Data.Store) => storeJson ([key, [], wrong, missing].map fun k => (k, s k))
  let initial ← snapshot store
  let replies ← commands.mapM fun (_, command) => do
    let (result, next) := Data.SortedSets.step store command
    unless (← snapshot next) == initial do throw "a score read changed the fixture store"
    responseJson (response result)
  let suffix := frames.headD []
  let bad ← rejected.mapM fun (name, argv) => do
    let bytes := frame inline argv
    match WireHistory.SortedScores.decodeFrame config (bytes ++ suffix) with
    | .ok (.error _, rest) =>
      unless rest == suffix do throw s!"lost suffix in {name}"
      return (name, octets bytes)
    | _ => throw s!"unexpected admission or framing failure in {name}"
  return Json.mkObj [("encoding", .str (if inline then "inline" else "RESP2")),
    ("multi", octets multi), ("exec", octets exec), ("frames", toJson (frames.map octets)),
    ("replies", toJson replies), ("store", initial),
    ("rejected", Json.mkObj bad)]

private def fixture : Except String Json := do
  return Json.mkObj [("mixed", toJson [← mixed false, ← mixed true]),
    ("boundaries", toJson [← boundaries true, ← boundaries false])]

public def main : IO Unit := do
  match fixture with
  | .ok json => IO.println json.compress
  | .error reason => throw (IO.userError reason)
