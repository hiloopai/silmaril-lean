module

public import Silmaril.Servers.Redis.WireExec.Streams.Defs
import Silmaril.Servers.Redis.WireExec.Streams.Thms
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireHistory.Streams.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Trace.Thms
import Silmaril.Servers.Redis.Wire.Thms
import all Silmaril.Servers.Redis.Data.Stream.Defs
import all Silmaril.Servers.Redis.Data.Keyspace.Defs
import all Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.Bitmaps.Defs
import all Silmaril.Servers.Redis.Data.Sets.Defs
import all Silmaril.Servers.Redis.Data.Strings.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Init.Data.Int.Repr
import all Init.Data.Repr
import all Init.Data.List.Sort.Basic
import all Init.Data.List.SplitOn.Basic

namespace Silmaril.Servers.Redis.WireExec.Streams

set_option maxRecDepth 4096

open Data (Limits Response)
open Data.Stream (ID Entry)
open Data.Stream.AddNoMkstream (Trim)
open Data.AdmissibleHistory (Completed serialLog)
open Data.TypedExec (ActionReply batchLog)
open WireHistory (Slot)
open ListArgv (ascii)

private def binary : Key := [0, 255]
private def wrong := ascii "wrong"
private def absent := ascii "absent"
private def stable := ascii "stable"
private def zkey := ascii "z"
private def pool := ascii "pool"
private def flipped := ascii "flipped"
private def maxKey := ascii "max-trim"
private def minKey := ascii "min-trim"
private def a := ascii "a"
private def b := ascii "b"

private def first : Entry := ⟨⟨0, 1⟩, ([], [0]), [([], [255]), ([13, 10, 34, 92], [])]⟩
private def second : Entry := ⟨⟨0, ID.maxComponent⟩, (a, b), []⟩
private def third : Entry := ⟨⟨1, 0⟩, (b, a), []⟩
private def fourth : Entry := { third with id := ⟨1, 7⟩ }
private def fifth : Entry := { third with id := ⟨1, 8⟩ }
private def sixth : Entry := { third with id := ⟨2, 0⟩ }
private def seventh : Entry := { third with id := ⟨2, 1⟩ }
private def eighth : Entry := { first with id := ⟨3, 0⟩, more := first.more ++ [(ascii "MINID", ascii "=")] }
private def ninth : Entry := { third with id := ⟨3, 1⟩ }
private def tenth : Entry := { third with id := ⟨3, 2⟩ }
private def eleventh : Entry := { third with id := ⟨4, 0⟩ }
private def twelfth : Entry :=
  { third with id := ⟨4, 1⟩, more := [(ascii "NOMKSTREAM", ascii "MAXLEN")] }
private def thirteenth : Entry := { third with id := ⟨5, 0⟩ }
private def fourteenth : Entry :=
  { twelfth with id := ⟨5, 1⟩, more := twelfth.more ++ [(ascii "MINID", ascii "LIMIT")] }
private def fifteenth : Entry := { fourteenth with id := thirteenth.id }
private def largest : Entry := { third with id := .max }
private def seedEntry : Entry := { third with id := ⟨5, 0⟩ }
private def keep (store : Data.Store) (key : Key) (entries : List Entry) (lastGenerated : ID) : Data.Store :=
  store.write key (some (.stream ⟨entries, lastGenerated⟩))

private def smallScore : Data.SortedSets.Score := ⟨0, by decide, by decide⟩
private def bigScore : Data.SortedSets.Score := ⟨0x3ff0000000000000, by decide, by decide⟩
private def aRank : Data.SortedSets.Entry := ⟨a, smallScore⟩
private def bRank : Data.SortedSets.Entry := ⟨b, bigScore⟩
private def initial : Data.Store :=
  let seeded := keep (Data.Store.empty.setString wrong [128]) stable [seedEntry] seedEntry.id
  let sorted := seeded.write zkey (some (.sortedSet ⟨[aRank, bRank], by decide, by decide⟩))
  sorted.write pool (some (.memberSet ⟨[a, b], by decide, by decide⟩))
private def withFirst := keep initial binary [first] first.id
private def withSecond := keep withFirst binary [first, second] second.id
private def withThird := keep withSecond binary [first, second, third] third.id
private def emptied := keep withThird binary [] third.id
private def copied := keep emptied [] [] third.id
private def withLargest := keep copied binary [largest] largest.id
private def exhausted := keep withLargest binary [] largest.id
private def withFourth := keep exhausted [] [fourth] fourth.id
private def ranked := withFourth.write zkey (some (.sortedSet ⟨[bRank], by decide, by decide⟩))
private def beforePop := ranked.setString flipped [128]
private def sample (chooseB : Bool) : Bytes := if chooseB then b else a
private def sampled (chooseB : Bool) : Data.Store :=
  beforePop.write pool (some (.memberSet ⟨[sample (!chooseB)], by simp, by simp⟩))
private def withFifth (chooseB : Bool) := keep (sampled chooseB) [] [fourth, fifth] fifth.id
private def withSixth (chooseB : Bool) := keep (withFifth chooseB) [] [fourth, fifth, sixth] sixth.id
private def afterMinID (chooseB : Bool) := keep (withSixth chooseB) [] [fifth, sixth] sixth.id
private def afterMaxLen (chooseB : Bool) := keep (afterMinID chooseB) [] [sixth] sixth.id
private def drained (chooseB : Bool) := keep (afterMaxLen chooseB) [] [] sixth.id
private def ending (chooseB : Bool) := keep (drained chooseB) [] [seventh] seventh.id
private def afterEighth (chooseB : Bool) := keep (ending chooseB) [] [eighth] eighth.id
private def emptyMax (chooseB : Bool) := keep (afterEighth chooseB) maxKey [] ninth.id
private def afterMaxAppend (chooseB : Bool) := keep (emptyMax chooseB) maxKey [tenth] tenth.id
private def afterNinth (chooseB : Bool) := keep (afterMaxAppend chooseB) [] [ninth] ninth.id
private def emptyMin (chooseB : Bool) := keep (afterNinth chooseB) [] [] tenth.id
private def afterMinAppend (chooseB : Bool) := keep (emptyMin chooseB) [] [eleventh] eleventh.id
private def addTrimEnding (chooseB : Bool) := keep (afterMinAppend chooseB) minKey [] ninth.id

private def noMkMaxDrained (chooseB : Bool) := keep (addTrimEnding chooseB) maxKey [] eleventh.id
private def noMkMaxAppended (chooseB : Bool) := keep (noMkMaxDrained chooseB) maxKey [twelfth] twelfth.id
private def noMkMinAppended (chooseB : Bool) := keep (noMkMaxAppended chooseB) minKey [tenth] tenth.id
private def noMkEnding (chooseB : Bool) := keep (noMkMinAppended chooseB) minKey [eleventh] eleventh.id

private def postMaxDrained (chooseB : Bool) := keep (noMkEnding chooseB) maxKey [] thirteenth.id
private def bareAppended (chooseB : Bool) := keep (postMaxDrained chooseB) maxKey [fourteenth] fourteenth.id
private def postMinEnding (chooseB : Bool) := keep (bareAppended chooseB) minKey [fifteenth] fifteenth.id

private def line (text : String) : Bytes := ascii (text ++ "\r\n")

private def escaped (byte : UInt8) : Bytes :=
  if 0x20 ≤ byte && byte < 0x7f && byte != 0x22 && byte != 0x5c then [byte]
  else
    let hex (n : UInt8) := if n < 10 then n + 0x30 else n + 0x57
    [0x5c, 0x78, hex (byte / 16), hex (byte % 16)]

private def frame (inline : Bool) (argv : List Bytes) : Bytes :=
  if inline then
    List.intercalate [0x20] (argv.map fun arg => [0x22] ++ arg.flatMap escaped ++ [0x22]) ++ line ""
  else
    line s!"*{argv.length}" ++ argv.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private abbrev stream (request : Data.Stream.Command) : Request := .inr (.base request)
private abbrev sorted (request : Data.SortedSets.Command) : Request := .inl (.inr request)
private abbrev bitmap (request : Data.Bitmaps.Command) : Request := .inl (.inl (.inr request))
private abbrev keyspace (request : Data.Keyspace.Command) : Request := .inl (.inl (.inl (.inr request)))
private abbrev string (request : Data.Strings.Command) : Request := .inl (.inl (.inl (.inl (.inr request))))
private abbrev legacy (request : WireHistory.Request) : Request := .inl (.inl (.inl (.inl (.inl request))))

private structure Call where
  argv : List Bytes
  request : Request
  reply : Response

private def call (name : String) (args : List Bytes) (request : Request) (reply : Response) : Call :=
  ⟨ascii name :: args, request, reply⟩

private def lens (key : Key) (reply : Response) : Call := call "xLeN" [key] (stream (.xlen key)) reply
private def entryArgs (entry : Entry) : List Bytes :=
  ascii entry.id.token :: entry.fields.flatMap (fun (field, value) => [field, value])
private def add (key : Key) (entry : Entry) (reply : Response) : Call :=
  call "xAdD" (key :: entryArgs entry) (stream (.xadd key entry false)) reply
private def del (key : Key) (id : ID) (more : List ID) (reply : Response) : Call :=
  call "XdEl" (key :: (id :: more).map (ascii ∘ ID.token)) (stream (.xdel key id more)) reply
private def trimArgs (key : Key) (strategy threshold : String) (exact : Bool) : List Bytes :=
  [key, ascii strategy] ++ (if exact then [ascii "="] else []) ++ [ascii threshold]
private def maxLen (key : Key) (count : Nat) (exact : Bool) (reply : Response) : Call :=
  call "xTrIm" (trimArgs key "mAxLeN" (toString count) exact) (.inr (.xtrimMaxLen key count)) reply
private def minID (key : Key) (cutoff : ID) (exact : Bool) (reply : Response) : Call :=
  call "xTrIm" (trimArgs key "mInId" cutoff.token exact) (.inr (.xtrimMinID key cutoff)) reply
private def addMaxLen (key : Key) (count : Nat) (exact : Bool) (entry : Entry) (reply : Response) : Call :=
  call "xAdD" (trimArgs key "mAxLeN" (toString count) exact ++ entryArgs entry)
    (.inr (.xaddMaxLen key count entry)) reply
private def addMinID (key : Key) (cutoff : ID) (exact : Bool) (entry : Entry) (reply : Response) : Call :=
  call "xAdD" (trimArgs key "mInId" cutoff.token exact ++ entryArgs entry)
    (.inr (.xaddMinID key cutoff entry)) reply
private def addNoMkstream (key : Key) (trim : Trim) (exact : Bool) (entry : Entry)
    (reply : Response) (afterTrim := false) : Call :=
  let (strategy, threshold) := match trim with
    | .maxLen count => ("mAxLeN", toString count)
    | .minID cutoff => ("mInId", cutoff.token)
  let modifier := ascii "nOmKsTrEaM"
  let args := if afterTrim then trimArgs key strategy threshold exact ++ [modifier]
    else key :: trimArgs modifier strategy threshold exact
  call "xAdD" (args ++ entryArgs entry) (.inr (.xaddNoMkstream key trim entry)) reply

private def bareNoMkstream (key : Key) (entry : Entry) (reply : Response) : Call :=
  call "xAdD" (key :: ascii "nOmKsTrEaM" :: entryArgs entry) (stream (.xadd key entry true)) reply

private def ranges (key : Key) (lo hi : Data.Stream.Bound) (count : Option Int) (rev : Bool)
    (reply : Response) : Call :=
  let token : Data.Stream.Bound → Bytes := fun bound => ascii <| match bound with
    | .minimum => "-"
    | .maximum => "+"
    | .id id _ => id.token
    | .milliseconds ms _ => toString ms
  let opts := count.elim [] (fun n => [ascii "cOuNt", ascii (toString n)])
  if rev then call "XrEvRaNgE" (key :: token hi :: token lo :: opts) (stream (.xrevrange key hi lo count)) reply
  else call "XrAnGe" (key :: token lo :: token hi :: opts) (stream (.xrange key lo hi count)) reply

private def allRange (key : Key) (count : Option Int) (rev : Bool) (reply : Response) : Call :=
  ranges key .minimum .maximum count rev reply
private def rows (entries : List Entry) : Response := .ok (.array (entries.map Entry.reply))
private def int (n : Int) : Response := .ok (.integer n)
private def wrongType : Response := .error .wrongType
private def deletionTail : List ID := [first.id, second.id, third.id, .min]
private def popReply (chooseB : Bool) : Response := .ok (.array [.bulk (sample chooseB)])

private def operations (chooseB : Bool) : List Call :=
  [lens binary (int 0),
   allRange absent (some 0) false (rows []),
   del absent first.id [] (int 0),
   add wrong { first with id := .min } (.error .streamZeroID),
   add binary first (.ok first.id.reply),
   call "LPUSH" [binary, a] (legacy (WireHistory.ofList (.inl (.lpush binary a [])))) wrongType,
   add binary second (.ok second.id.reply),
   add binary third (.ok third.id.reply),
   allRange binary none false (rows [first, second, third]),
   ranges binary (.id first.id) (.id third.id) (some 2) true (rows [third, second]),
   ranges binary (.id second.id) (.id second.id) none false (rows [second]),
   ranges binary (.id third.id) (.id first.id) none false (rows []),
   lens wrong wrongType,
   add wrong first wrongType,
   del wrong first.id [] wrongType,
   allRange wrong (some 0) true wrongType,
   allRange binary (some 0) false (.ok .nullArray),
   allRange binary (some (-9223372036854775808)) true (.ok .nullArray),
   del binary first.id deletionTail (int 3),
   del binary first.id deletionTail (int 0),
   lens binary (int 0),
   add binary third (.error .streamIDNotIncreasing),
   call "CoPy" [binary, []] (keyspace (.copy binary [] false)) (int 1),
   add binary largest (.ok largest.id.reply),
   ranges binary (.id .max) .maximum (some 9223372036854775807) false (rows [largest]),
   del binary largest.id [largest.id] (int 1),
   add binary third (.error .streamIDExhausted),
   call "GET" [binary] (legacy (WireHistory.ofList (.inl (.get binary)))) wrongType,
   add [] fourth (.ok fourth.id.reply),
   call "SETNX" [wrong, a] (string (.setnx wrong a)) (int 0),
   call "ZREM" [zkey, a] (sorted (.zrem zkey a [])) (int 1),
   call "ZCARD" [zkey] (sorted (.zcard zkey)) (int 1),
   call "BITPOS" [wrong, ascii "0"] (bitmap (.bitpos wrong 0 .whole)) (int 1),
   call "BITOP" [ascii "dIfF", flipped, wrong, absent] (bitmap (.bitop .diff flipped wrong [absent])) (int 1),
   call "HGET" [absent, a] (legacy (WireHistory.ofHash (.inl (.hget absent a)))) (.ok .null),
   call "SPOP" [pool, ascii "1"] (legacy (WireHistory.ofSet (.spop pool (some 1)))) (popReply chooseB),
   allRange [] none true (rows [fourth])]

private def trimOperations : List Call :=
  [maxLen absent 9223372036854775807 false (int 0),
   minID absent .max true (int 0),
   maxLen wrong 0 true wrongType,
   minID wrong .min false wrongType,
   add [] fifth (.ok fifth.id.reply),
   add [] sixth (.ok sixth.id.reply),
   minID [] fifth.id true (int 1),
   allRange [] none false (rows [fifth, sixth]),
   maxLen [] 1 false (int 1),
   maxLen [] 1 false (int 0),
   maxLen [] 0 true (int 1),
   add [] sixth (.error .streamIDNotIncreasing),
   allRange [] none false (rows []),
   add [] seventh (.ok seventh.id.reply),
   allRange [] none true (rows [seventh]),
   call "SETNX" [wrong, a] (string (.setnx wrong a)) (int 0)]

private def addTrimOperations : List Call :=
  [addMaxLen [] 1 false eighth (.ok eighth.id.reply),
   allRange [] none false (rows [eighth]),
   addMaxLen maxKey 0 true ninth (.ok ninth.id.reply),
   addMaxLen maxKey 0 true ninth (.error .streamIDNotIncreasing),
   lens maxKey (int 0),
   add maxKey ninth (.error .streamIDNotIncreasing),
   add maxKey tenth (.ok tenth.id.reply),
   allRange maxKey none false (rows [tenth]),
   addMinID [] ninth.id true ninth (.ok ninth.id.reply),
   allRange [] none false (rows [ninth]),
   addMinID [] .max false tenth (.ok tenth.id.reply),
   addMinID [] .max false tenth (.error .streamIDNotIncreasing),
   add [] tenth (.error .streamIDNotIncreasing),
   allRange [] none false (rows []),
   add [] eleventh (.ok eleventh.id.reply),
   allRange [] none true (rows [eleventh]),
   addMaxLen wrong 9223372036854775807 true { third with id := .min } (.error .streamZeroID),
   addMaxLen wrong 1 false eighth wrongType,
   addMinID wrong .min true eighth wrongType,
   addMaxLen binary 1 false eighth (.error .streamIDExhausted),
   addMinID binary .min false eighth (.error .streamIDExhausted),
   addMinID minKey .max false ninth (.ok ninth.id.reply),
   lens minKey (int 0),
   addMinID absent .max true { third with id := .min } (.error .streamZeroID)]

private def noMkOperations : List Call :=
  [addNoMkstream absent (.maxLen 0) true eleventh (.ok .null),
   addNoMkstream absent (.minID .max) false tenth (.ok .null),
   addNoMkstream absent (.maxLen 9223372036854775807) false { third with id := .min } (.error .streamZeroID),
   addNoMkstream wrong (.minID .min) true { third with id := .min } (.error .streamZeroID),
   addNoMkstream wrong (.minID .min) true tenth wrongType,
   addNoMkstream binary (.maxLen 1) false eleventh (.error .streamIDExhausted),
   addNoMkstream maxKey (.maxLen 0) true eleventh (.ok eleventh.id.reply),
   addNoMkstream maxKey (.maxLen 0) true eleventh (.error .streamIDNotIncreasing),
   allRange maxKey none false (rows []),
   addNoMkstream maxKey (.minID .min) false twelfth (.ok twelfth.id.reply),
   addNoMkstream minKey (.minID tenth.id) true tenth (.ok tenth.id.reply),
   addNoMkstream minKey (.minID eleventh.id) false eleventh (.ok eleventh.id.reply),
   allRange minKey none true (rows [eleventh]),
   lens absent (int 0),
   bareNoMkstream absent thirteenth (.ok .null),
   bareNoMkstream wrong thirteenth wrongType,
   bareNoMkstream wrong { third with id := .min } (.error .streamZeroID),
   addNoMkstream absent (.maxLen 0) true eleventh (.ok .null) (afterTrim := true),
   addNoMkstream absent (.minID .max) false thirteenth (.ok .null) (afterTrim := true),
   addNoMkstream maxKey (.maxLen 0) false thirteenth (.ok thirteenth.id.reply) (afterTrim := true),
   bareNoMkstream maxKey thirteenth (.error .streamIDNotIncreasing),
   bareNoMkstream maxKey fourteenth (.ok fourteenth.id.reply),
   addNoMkstream minKey (.minID fifteenth.id) true fifteenth (.ok fifteenth.id.reply) (afterTrim := true),
   addNoMkstream minKey (.minID fifteenth.id) false fifteenth (.error .streamIDNotIncreasing)
     (afterTrim := true),
   addNoMkstream wrong (.maxLen 1) true thirteenth wrongType (afterTrim := true),
   addNoMkstream wrong (.minID .min) false thirteenth wrongType (afterTrim := true),
   addNoMkstream wrong (.maxLen 0) false { third with id := .min } (.error .streamZeroID)
     (afterTrim := true),
   allRange maxKey none false (rows [fourteenth]),
   allRange minKey none true (rows [fifteenth]),
   lens absent (int 0)]

private def exactOperations := trimOperations ++ addTrimOperations

/-- Both orientations exercise inline and multibulk frames in the same replay. -/
private def noMkFrames (inline : Bool) : List (Bytes × Response) :=
  noMkOperations.mapIdx fun i item =>
    (frame (if i % 2 == 0 then inline else !inline) item.argv, item.reply)

private def limits : Limits := ⟨1048576⟩

/-- The counted pop's concrete reply fixes the remaining member in the shared store. -/
theorem sampleCorrelation (chooseB : Bool) {next : Data.Store}
    (h : WireHistory.Streams.atomic limits beforePop (legacy (WireHistory.ofSet (.spop pool (some 1))))
      (popReply chooseB) next) : next = sampled chooseB := by
  obtain ⟨choice, step⟩ := h
  change (Data.Sets.Internal.sample beforePop pool [a, b] (some 1) true choice).map
    (fun (reply, store) => (Except.ok reply, store)) = some (popReply chooseB, next) at step
  unfold Data.Sets.Internal.sample at step
  split at step
  · simp only [Option.isSome_some, ite_true, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, Except.ok.injEq, popReply, Data.Reply.array.injEq] at step
    obtain ⟨head, tail, rfl, same, empty⟩ := List.map_eq_cons_iff.mp step.1
    have headEq := Data.Reply.bulk.inj same
    have tailEq := List.map_eq_nil_iff.mp empty
    subst head tail
    cases chooseB <;> exact step.2.symm
  · cases step

private def queueSlots : List Slot :=
  (operations false).mapIdx fun i _ => ⟨101 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩
private def queuedBytes (inline : Bool) : Bytes := (operations false).flatMap (frame inline ∘ Call.argv)
private def replies (chooseB : Bool) : List Response := (operations chooseB).map Call.reply
private def multiSlot : Slot := ⟨100, 0, 1⟩
private def execSlot : Slot := ⟨300, 2 + 2 * (operations false).length, 5 + 2 * (operations false).length⟩
private def readSlot : Slot := ⟨400, execSlot.invoked + 1, execSlot.invoked + 2⟩
private def readBytes (inline : Bool) := frame inline (lens [] (int 0)).argv
private def readRequest := stream (.xlen [])
private def multiBytes (inline : Bool) := frame inline [ascii "mUlTi"]
private def execBytes (inline : Bool) := frame inline [ascii "eXeC"]

private def calls : History Request :=
  (queueSlots.zip (operations false)).map fun (slot, command) => invoke 0 slot command.request
private def observer (inline : Bool) : ClientLog := ⟨1, readBytes inline, .commands [readSlot]⟩
private def readCall : Invocation Action := invoke 1 readSlot (.command readRequest)
private def batch : Batch Request := ⟨multiSlot, calls, execSlot⟩
private def transaction (inline : Bool) : ClientLog :=
  ⟨0, multiBytes inline ++ queuedBytes inline ++ execBytes inline,
    .transaction [] multiSlot queueSlots execSlot []⟩

private def responseAt (chooseB : Bool) (id : Nat) : Response :=
  ((queueSlots.zip (replies chooseB)).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def execReplyAt (chooseB : Bool) (observation : Response) (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if queueSlots.any (fun slot => slot.id == id) then .queued
  else if id == execSlot.id then .exec (replies chooseB)
  else .command observation

private def execHistory (chooseB : Bool) (observation : Response) : Completed Action ActionReply :=
  ⟨[batch.call 0, readCall], FrameReply.actionReply ∘ execReplyAt chooseB observation⟩

private def unbatched (inline : Bool) : WireHistory.ClientLog := ⟨0, queuedBytes inline, queueSlots⟩
private def unbatchedHistory (chooseB : Bool) : Completed Request Response := ⟨calls, responseAt chooseB⟩

private theorem fifoLegal (chooseB : Bool) :
    State.Legal (WireHistory.Streams.atomic limits) initial (batchLog batch.fifo (replies chooseB))
      (sampled chooseB) := by
  refine ⟨initial, rfl, initial, rfl, initial, rfl, initial, rfl,
    withFirst, rfl, withFirst, rfl, withSecond, rfl, withThird, rfl,
    withThird, by cbv, withThird, by cbv, withThird, by cbv, withThird, by cbv,
    withThird, rfl, withThird, rfl, withThird, rfl, withThird, rfl,
    withThird, rfl, withThird, by cbv, emptied, rfl, emptied, rfl, emptied, rfl, emptied, rfl,
    copied, rfl, withLargest, rfl, withLargest, by cbv, exhausted, rfl, exhausted, rfl,
    exhausted, rfl, withFourth, rfl, withFourth, rfl, ranked, rfl, ranked, rfl,
    ranked, rfl, beforePop, rfl, beforePop, ⟨_, rfl, rfl, rfl⟩,
    sampled chooseB, ⟨[sample chooseB], ?_⟩, sampled chooseB, ?_, rfl⟩
  · cases chooseB <;> rfl
  · cases chooseB <;> rfl

set_option maxHeartbeats 8000000 in
theorem queuedSlots (inline : Bool) :
    decodeClient (transaction inline) = some ⟨[], some batch, []⟩ ∧
      batch.queued.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = queueSlots ∧
      (batch.call 0).id = execSlot.id := by
  constructor
  · cases inline <;> cbv
  · cbv

set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 300000 in
private theorem completed (inline chooseB : Bool) (observation : Response) :
    complete [transaction inline, observer inline] (execReplyAt chooseB observation) =
      some (execHistory chooseB observation) := by
  have clean : Clean [transaction inline, observer inline] (execReplyAt chooseB observation) :=
    of_decide_eq_true (by cbv)
  have read : decodeClient (observer inline) = some ⟨[invoke 1 readSlot readRequest], none, []⟩ := by
    cases inline <;> cbv
  exact (complete_iff ..).mpr ⟨clean, _, .cons
    ⟨_, (decodeClient_iff ..).mp (queuedSlots inline).1, rfl⟩
    (.cons ⟨_, (decodeClient_iff ..).mp read, rfl⟩ .nil), rfl⟩

private def beforeReply := int 0
private def afterReply := int 1

/-- Each request encoding and sample admits both observer orders around the atomic EXEC. -/
theorem execBothOrders (inline chooseB : Bool) :
    wireReplay limits initial [transaction inline, observer inline] (execReplyAt chooseB beforeReply) [1, 0]
      (serialLog (execHistory chooseB beforeReply).reply [readCall, batch.call 0], sampled chooseB) ∧
    wireReplay limits initial [transaction inline, observer inline] (execReplyAt chooseB afterReply) [0, 0]
      (serialLog (execHistory chooseB afterReply).reply [batch.call 0, readCall], sampled chooseB) := by
  constructor
  · apply (wireReplay_iff _ _ _ _ _ _ (completed ..)).mpr
    exact ⟨_, rfl, rfl, .cons rfl (.cons ⟨rfl, fifoLegal chooseB⟩ (.nil _))⟩
  · apply (wireReplay_iff _ _ _ _ _ _ (completed ..)).mpr
    refine ⟨_, rfl, rfl, .cons ⟨rfl, fifoLegal chooseB⟩ (.cons ?_ (.nil _))⟩
    cases chooseB <;> rfl

set_option maxHeartbeats 8000000 in
theorem unbatchedReplay (inline chooseB : Bool) :
    ∃ choices, WireHistory.Streams.wireReplay limits initial [unbatched inline] (responseAt chooseB) choices
      (serialLog (responseAt chooseB) calls, sampled chooseB) := by
  apply (WireHistory.Streams.wireOutcomes_iff ..).mpr
  refine ⟨unbatchedHistory chooseB, ?_, calls, ?_, rfl, ?_, fifoLegal chooseB⟩
  · cases inline <;> cbv
  · have scheduled : Trace.scSchedule? calls (List.replicate (operations false).length 0) = some calls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

theorem repeatedOccurrences (chooseB : Bool) :
    (batch.occurrences (replies chooseB))[18]? =
      some (155, ⟨18, stream (.xdel binary first.id deletionTail), int 3⟩) ∧
    (batch.occurrences (replies chooseB))[19]? =
      some (158, ⟨19, stream (.xdel binary first.id deletionTail), int 0⟩) ∧
    (batch.occurrences (replies chooseB))[21]? =
      some (164, ⟨21, stream (.xadd binary third false), .error .streamIDNotIncreasing⟩) := by
  cases chooseB <;> cbv

theorem fifoOccurrences (inline chooseB : Bool) :
    execReplyAt chooseB afterReply multiSlot.id = .multiOK ∧
      (∀ slot ∈ queueSlots, execReplyAt chooseB afterReply slot.id = .queued) ∧
      execReplyAt chooseB afterReply execSlot.id = .exec (replies chooseB) ∧
      (batch.occurrences (replies chooseB)).map Prod.fst = queueSlots.map Slot.id ∧
      ((batch.occurrences (replies chooseB)).map Prod.snd).map State.Op.req = batch.fifo ∧
      ((batch.occurrences (replies chooseB)).map Prod.snd).map State.Op.resp = replies chooseB ∧
      ∃ after, State.Legal (WireHistory.Streams.atomic limits) initial
        ((batch.occurrences (replies chooseB)).map Prod.snd) after ∧
        State.Legal (atomic limits) after
          (serialLog (execHistory chooseB afterReply).reply [readCall]) (sampled chooseB) := by
  have source := (decodeClient_iff (transaction inline) ⟨[], some batch, []⟩).mp (queuedSlots inline).1
  obtain ⟨multi, queued, exec, before, after, first, ids, requests, observed, fifo, tail⟩ :=
    replay_exec (log := transaction inline) (batch := batch) (front := [])
      (back := serialLog (execHistory chooseB afterReply).reply [readCall]) (replies := replies chooseB)
      (List.mem_cons_self ..) rfl source (execBothOrders inline chooseB).2
  change initial = before at first
  exact ⟨multi, queued, exec, ids, requests, observed, after, first.symm ▸ fifo, tail⟩

private def trimSlots : List Slot :=
  exactOperations.mapIdx fun i _ => ⟨212 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩
private def trimCalls : History Request :=
  (trimSlots.zip exactOperations).map fun (slot, command) => invoke 0 slot command.request
private def trimReplies : List Response := exactOperations.map Call.reply
private def trimBytes (inline : Bool) : Bytes := exactOperations.flatMap (frame inline ∘ Call.argv)
private def trimExecSlot : Slot := ⟨600, 2 + 2 * exactOperations.length, 3 + 2 * exactOperations.length⟩
private def trimBatch : Batch Request := ⟨multiSlot, trimCalls, trimExecSlot⟩
private def trimTransaction (inline : Bool) : ClientLog :=
  ⟨0, multiBytes inline ++ trimBytes inline ++ execBytes inline,
    .transaction [] multiSlot trimSlots trimExecSlot []⟩

private def trimReplyAt (id : Nat) : Response :=
  ((trimSlots.zip trimReplies).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def trimExecReplyAt (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if id == trimExecSlot.id then .exec trimReplies
  else .queued

private def trimExecHistory : Completed Action ActionReply :=
  ⟨[trimBatch.call 0], FrameReply.actionReply ∘ trimExecReplyAt⟩

private theorem trimFifoLegal :
    State.Legal (WireHistory.Streams.atomic limits) (sampled false)
      (batchLog trimBatch.fifo trimReplies) (addTrimEnding false) := by
  refine ⟨sampled false, rfl, sampled false, rfl, sampled false, rfl, sampled false, rfl,
    withFifth false, rfl, withSixth false, rfl,
    afterMinID false, rfl, afterMinID false, by cbv,
    afterMaxLen false, rfl, afterMaxLen false, rfl, drained false, rfl,
    drained false, rfl, drained false, by cbv,
    ending false, rfl, ending false, by cbv, ending false, rfl,
    afterEighth false, rfl, afterEighth false, by cbv,
    emptyMax false, rfl, emptyMax false, rfl, emptyMax false, rfl,
    emptyMax false, rfl, afterMaxAppend false, rfl, afterMaxAppend false, by cbv,
    afterNinth false, rfl, afterNinth false, by cbv,
    emptyMin false, rfl, emptyMin false, rfl, emptyMin false, rfl, emptyMin false, by cbv,
    afterMinAppend false, rfl, afterMinAppend false, by cbv,
    afterMinAppend false, rfl, afterMinAppend false, rfl, afterMinAppend false, rfl,
    afterMinAppend false, rfl, afterMinAppend false, rfl,
    addTrimEnding false, rfl, addTrimEnding false, rfl, addTrimEnding false, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem trimDecoded (inline : Bool) :
    decodeClient (trimTransaction inline) = some ⟨[], some trimBatch, []⟩ := by
  cases inline <;> cbv

/-- Replay the exact trim segment with identified calls and the entire ending store. -/
theorem trimUnbatchedReplay (inline : Bool) :
    ∃ choices, WireHistory.Streams.wireReplay limits (sampled false)
      [⟨0, trimBytes inline, trimSlots⟩] trimReplyAt choices
      (serialLog trimReplyAt trimCalls, addTrimEnding false) := by
  apply (WireHistory.Streams.wireOutcomes_iff ..).mpr
  refine ⟨⟨trimCalls, trimReplyAt⟩, ?_, trimCalls, ?_, rfl, ?_, trimFifoLegal⟩
  · cases inline <;> cbv
  · have scheduled : Trace.scSchedule? trimCalls (List.replicate exactOperations.length 0) =
        some trimCalls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 300000 in
theorem trimExecReplay (inline : Bool) :
    wireReplay limits (sampled false) [trimTransaction inline] trimExecReplyAt [0]
      (serialLog trimExecHistory.reply [trimBatch.call 0], addTrimEnding false) := by
  have clean : Clean [trimTransaction inline] trimExecReplyAt := of_decide_eq_true (by cbv)
  have completeTrim : complete [trimTransaction inline] trimExecReplyAt = some trimExecHistory :=
    (complete_iff ..).mpr ⟨clean, _, .cons
      ⟨_, (decodeClient_iff ..).mp (trimDecoded inline), rfl⟩ .nil, rfl⟩
  apply (wireReplay_iff _ _ _ _ _ _ completeTrim).mpr
  exact ⟨_, rfl, rfl, .cons ⟨rfl, trimFifoLegal⟩ (.nil _)⟩

/-- Keep the IDs of the exact submitted frames, including the identical MAXLEN frames. -/
theorem trimFifoOrigins (inline : Bool) :
    (∀ slot ∈ trimSlots, trimExecReplyAt slot.id = .queued) ∧
    (trimBatch.occurrences trimReplies).map Prod.fst = trimSlots.map Slot.id ∧
    ((trimBatch.occurrences trimReplies).map Prod.snd).map State.Op.req = trimBatch.fifo ∧
    ((trimBatch.occurrences trimReplies).map Prod.snd).map State.Op.resp = trimReplies := by
  have source := (decodeClient_iff ..).mp (trimDecoded inline)
  obtain ⟨_, queued, _, _, _, _, ids, requests, observed, _, _⟩ :=
    replay_exec (log := trimTransaction inline) (batch := trimBatch) (front := []) (back := [])
      (replies := trimReplies) (List.mem_cons_self ..) rfl source (trimExecReplay inline)
  exact ⟨queued, ids, requests, observed⟩

theorem trimOccurrences :
    (trimBatch.occurrences trimReplies)[2]? = some (218, ⟨2, .inr (.xtrimMaxLen wrong 0), wrongType⟩) ∧
    (trimBatch.occurrences trimReplies)[3]? = some (221, ⟨3, .inr (.xtrimMinID wrong .min), wrongType⟩) ∧
    (trimBatch.occurrences trimReplies)[6]? = some (230, ⟨6, .inr (.xtrimMinID [] fifth.id), int 1⟩) ∧
    (trimBatch.occurrences trimReplies)[8]? = some (236, ⟨8, .inr (.xtrimMaxLen [] 1), int 1⟩) ∧
    (trimBatch.occurrences trimReplies)[9]? = some (239, ⟨9, .inr (.xtrimMaxLen [] 1), int 0⟩) := by
  cbv

/-- Identical append-and-trim frames keep distinct origins and replies. The FIFO then
rejects a plain append at the retained ID and admits a newer ID before the read. -/
theorem addTrimOccurrences :
    (trimBatch.occurrences trimReplies)[18]? =
      some (266, ⟨18, .inr (.xaddMaxLen maxKey 0 ninth), .ok ninth.id.reply⟩) ∧
    (trimBatch.occurrences trimReplies)[19]? =
      some (269, ⟨19, .inr (.xaddMaxLen maxKey 0 ninth), .error .streamIDNotIncreasing⟩) ∧
    (trimBatch.occurrences trimReplies)[21]? =
      some (275, ⟨21, stream (.xadd maxKey ninth false), .error .streamIDNotIncreasing⟩) ∧
    (trimBatch.occurrences trimReplies)[22]? =
      some (278, ⟨22, stream (.xadd maxKey tenth false), .ok tenth.id.reply⟩) ∧
    (trimBatch.occurrences trimReplies)[23]? =
      some (281, ⟨23, stream (.xrange maxKey .minimum .maximum none), rows [tenth]⟩) ∧
    (trimBatch.occurrences trimReplies)[26]? =
      some (290, ⟨26, .inr (.xaddMinID [] .max tenth), .ok tenth.id.reply⟩) ∧
    (trimBatch.occurrences trimReplies)[27]? =
      some (293, ⟨27, .inr (.xaddMinID [] .max tenth), .error .streamIDNotIncreasing⟩) ∧
    (trimBatch.occurrences trimReplies)[28]? =
      some (296, ⟨28, stream (.xadd [] tenth false), .error .streamIDNotIncreasing⟩) ∧
    (trimBatch.occurrences trimReplies)[29]? =
      some (299, ⟨29, stream (.xrange [] .minimum .maximum none), rows []⟩) ∧
    (trimBatch.occurrences trimReplies)[30]? =
      some (302, ⟨30, stream (.xadd [] eleventh false), .ok eleventh.id.reply⟩) ∧
    (trimBatch.occurrences trimReplies)[31]? =
      some (305, ⟨31, stream (.xrevrange [] .maximum .minimum none), rows [eleventh]⟩) := by
  cbv

private def noMkSlots : List Slot :=
  (List.range noMkOperations.length).map fun i => ⟨332 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩
private def noMkCalls : History Request :=
  (noMkSlots.zip noMkOperations).map fun (slot, command) => invoke 0 slot command.request
private def noMkReplies : List Response := noMkOperations.map Call.reply
private def noMkBytes (inline : Bool) : Bytes := (noMkFrames inline).flatMap Prod.fst
private def noMkExecSlot : Slot := ⟨600, 2 + 2 * noMkOperations.length, 3 + 2 * noMkOperations.length⟩
private def noMkBatch : Batch Request := ⟨multiSlot, noMkCalls, noMkExecSlot⟩
private def noMkTransaction (inline : Bool) : ClientLog :=
  ⟨0, multiBytes inline ++ noMkBytes inline ++ execBytes inline,
    .transaction [] multiSlot noMkSlots noMkExecSlot []⟩

private def noMkReplyAt (id : Nat) : Response :=
  ((noMkSlots.zip noMkReplies).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def noMkExecReplyAt (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if id == noMkExecSlot.id then .exec noMkReplies
  else .queued

private def noMkExecHistory : Completed Action ActionReply :=
  ⟨[noMkBatch.call 0], FrameReply.actionReply ∘ noMkExecReplyAt⟩

private theorem noMkFifoLegal :
    State.Legal (WireHistory.Streams.atomic limits) (addTrimEnding false)
      (batchLog noMkBatch.fifo noMkReplies) (postMinEnding false) := by
  refine ⟨addTrimEnding false, rfl, addTrimEnding false, rfl, addTrimEnding false, rfl,
    addTrimEnding false, rfl, addTrimEnding false, rfl, addTrimEnding false, rfl,
    noMkMaxDrained false, rfl, noMkMaxDrained false, rfl, noMkMaxDrained false, by cbv,
    noMkMaxAppended false, rfl, noMkMinAppended false, rfl, noMkEnding false, rfl,
    noMkEnding false, by cbv, noMkEnding false, rfl,
    noMkEnding false, rfl, noMkEnding false, rfl, noMkEnding false, rfl,
    noMkEnding false, rfl, noMkEnding false, rfl, postMaxDrained false, rfl,
    postMaxDrained false, rfl, bareAppended false, rfl, postMinEnding false, rfl,
    postMinEnding false, rfl, postMinEnding false, rfl, postMinEnding false, rfl,
    postMinEnding false, rfl, postMinEnding false, by cbv, postMinEnding false, by cbv,
    postMinEnding false, rfl, rfl⟩

private theorem appendStreamLogs {before after : Bytes} {leftSlots rightSlots : List Slot}
    {leftCalls rightCalls : History Request}
    (left : WireHistory.Streams.Decodes 0 before leftSlots leftCalls)
    (right : WireHistory.Streams.Decodes 0 after rightSlots rightCalls) :
    WireHistory.Streams.Decodes 0 (before ++ after) (leftSlots ++ rightSlots) (leftCalls ++ rightCalls) := by
  induction left with
  | nil => exact right
  | cons frame parsed _ ih => simpa only [List.append_assoc, List.cons_append] using
      WireHistory.DecodesWith.cons frame parsed ih

set_option maxHeartbeats 4000000 in
private theorem noMkDecodedLog (inline : Bool) :
    WireHistory.Streams.Decodes 0 (noMkBytes inline) noMkSlots noMkCalls := by
  -- Compose the two decoded segments at a complete frame boundary.
  have front : WireHistory.Streams.Decodes 0 (((noMkFrames inline).take 14).flatMap Prod.fst)
      (noMkSlots.take 14) (noMkCalls.take 14) :=
    (WireHistory.Streams.decodeLog_iff ..).mp (by cases inline <;> cbv)
  have back : WireHistory.Streams.Decodes 0 (((noMkFrames inline).drop 14).flatMap Prod.fst)
      (noMkSlots.drop 14) (noMkCalls.drop 14) :=
    (WireHistory.Streams.decodeLog_iff ..).mp (by cases inline <;> cbv)
  simpa only [← List.flatMap_append, List.take_append_drop, noMkBytes] using appendStreamLogs front back

private theorem noMkDecoded (inline : Bool) :
    decodeClient (noMkTransaction inline) = some ⟨[], some noMkBatch, []⟩ := by
  obtain ⟨wire, framed, bytes⟩ := (Wire.readFrame_iff (multiBytes inline) [ascii "mUlTi"] []).mp
    (by cases inline <;> cbv)
  rw [List.append_nil] at bytes
  have multi : Control.multi.Prefix ((multiBytes inline ++ noMkBytes inline) ++ execBytes inline)
      (noMkBytes inline ++ execBytes inline) :=
    ⟨multiBytes inline, ascii "mUlTi", bytes ▸ framed, rfl, List.append_assoc ..⟩
  have exec : Control.exec.Prefix (execBytes inline) [] :=
    (control_read_iff ..).mp (by cases inline <;> cbv)
  exact (decodeClient_iff ..).mpr
    (.transaction ⟨[], .nil, rfl⟩ multi ⟨noMkBytes inline, noMkDecodedLog inline, rfl⟩ exec .nil)

set_option maxHeartbeats 4000000 in
theorem noMkstreamUnbatchedReplay (inline : Bool) :
    ∃ choices, WireHistory.Streams.wireReplay limits (addTrimEnding false)
      [⟨0, noMkBytes inline, noMkSlots⟩] noMkReplyAt choices
      (serialLog noMkReplyAt noMkCalls, postMinEnding false) := by
  apply (WireHistory.Streams.wireOutcomes_iff ..).mpr
  refine ⟨⟨noMkCalls, noMkReplyAt⟩, ?_, noMkCalls, ?_, rfl, ?_, noMkFifoLegal⟩
  · have decoded := (WireHistory.Streams.decodeLog_iff ..).mpr (noMkDecodedLog inline)
    have ordered : noMkSlots.Pairwise (fun a b => a.invoked < b.invoked) := of_decide_eq_true (by cbv)
    simp [WireHistory.completeWithAt, ordered, decoded, bind, Option.bind, pure]
  · have scheduled : Trace.scSchedule? noMkCalls (List.replicate noMkOperations.length 0) =
        some noMkCalls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

theorem noMkstreamExecReplay (inline : Bool) :
    wireReplay limits (addTrimEnding false) [noMkTransaction inline] noMkExecReplyAt [0]
      (serialLog noMkExecHistory.reply [noMkBatch.call 0], postMinEnding false) := by
  have clean : Clean [noMkTransaction inline] noMkExecReplyAt := by
    refine ⟨by simp [noMkTransaction], ⟨?_, ?_, ?_⟩, ?_⟩
    · exact of_decide_eq_true (by cbv)
    · exact of_decide_eq_true (by cbv)
    · intro request member
      change request ∈ (multiSlot :: noMkSlots ++ [noMkExecSlot]).map (fun slot => invoke 0 slot ()) at member
      obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
      rcases List.mem_cons.mp present with rfl | present
      · decide
      rcases List.mem_append.mp present with queued | exec
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp queued
        change 2 + 2 * i < 3 + 2 * i
        omega
      · rw [List.mem_singleton.mp exec]
        exact Nat.lt_succ_self _
    · intro log member
      rw [List.mem_singleton.mp member]
      constructor
      · unfold ClientLog.inOrder
        exact of_decide_eq_true (by cbv)
      · rfl
  have completeNoMk : complete [noMkTransaction inline] noMkExecReplyAt = some noMkExecHistory :=
    (complete_iff ..).mpr ⟨clean, _, .cons
      ⟨_, (decodeClient_iff ..).mp (noMkDecoded inline), rfl⟩ .nil, rfl⟩
  apply (wireReplay_iff _ _ _ _ _ _ completeNoMk).mpr
  exact ⟨_, rfl, rfl, .cons ⟨rfl, noMkFifoLegal⟩ (.nil _)⟩

theorem noMkstreamFifoOrigins (inline : Bool) :
    (∀ slot ∈ noMkSlots, noMkExecReplyAt slot.id = .queued) ∧
    (noMkBatch.occurrences noMkReplies).map Prod.fst = noMkSlots.map Slot.id ∧
    ((noMkBatch.occurrences noMkReplies).map Prod.snd).map State.Op.req = noMkBatch.fifo ∧
    ((noMkBatch.occurrences noMkReplies).map Prod.snd).map State.Op.resp = noMkReplies := by
  have source := (decodeClient_iff ..).mp (noMkDecoded inline)
  obtain ⟨_, queued, _, _, _, _, ids, requests, observed, _, _⟩ :=
    replay_exec (log := noMkTransaction inline) (batch := noMkBatch) (front := []) (back := [])
      (replies := noMkReplies) (List.mem_cons_self ..) rfl source (noMkstreamExecReplay inline)
  exact ⟨queued, ids, requests, observed⟩

/-- At one explicit ID, the missing key returns a null bulk, a present stream appends
and drains, and the repeated request fails with the retained ID. -/
theorem noMkstreamOccurrences :
    (noMkBatch.occurrences noMkReplies)[0]? =
      some (332, ⟨0, .inr (.xaddNoMkstream absent (.maxLen 0) eleventh), .ok .null⟩) ∧
    (noMkBatch.occurrences noMkReplies)[6]? =
      some (350, ⟨6, .inr (.xaddNoMkstream maxKey (.maxLen 0) eleventh), .ok eleventh.id.reply⟩) ∧
    (noMkBatch.occurrences noMkReplies)[7]? =
      some (353, ⟨7, .inr (.xaddNoMkstream maxKey (.maxLen 0) eleventh), .error .streamIDNotIncreasing⟩) ∧
    (noMkBatch.occurrences noMkReplies)[9]? =
      some (359, ⟨9, .inr (.xaddNoMkstream maxKey (.minID .min) twelfth), .ok twelfth.id.reply⟩) := by
  cbv

/-- The added spellings keep their own origins through clean EXEC, including when
distinct argv orders select the same typed transition. -/
theorem noMkstreamPostAndBareOccurrences :
    (noMkBatch.occurrences noMkReplies)[14]? =
      some (374, ⟨14, stream (.xadd absent thirteenth true), .ok .null⟩) ∧
    (noMkBatch.occurrences noMkReplies)[17]? =
      some (383, ⟨17, .inr (.xaddNoMkstream absent (.maxLen 0) eleventh), .ok .null⟩) ∧
    (noMkBatch.occurrences noMkReplies)[19]? =
      some (389, ⟨19, .inr (.xaddNoMkstream maxKey (.maxLen 0) thirteenth), .ok thirteenth.id.reply⟩) ∧
    (noMkBatch.occurrences noMkReplies)[20]? =
      some (392, ⟨20, stream (.xadd maxKey thirteenth true), .error .streamIDNotIncreasing⟩) ∧
    (noMkBatch.occurrences noMkReplies)[21]? =
      some (395, ⟨21, stream (.xadd maxKey fourteenth true), .ok fourteenth.id.reply⟩) ∧
    (noMkBatch.occurrences noMkReplies)[22]? =
      some (398, ⟨22, .inr (.xaddNoMkstream minKey (.minID fifteenth.id) fifteenth), .ok fifteenth.id.reply⟩) := by
  cbv

open StreamArgv (Error)

private abbrev Boundary := List Bytes × Error × Except String Data.Reply

private def boundary (argv : List String) (reason : Error) (reply : Except String Data.Reply) : Boundary :=
  (argv.map ascii, reason, reply)

private def wrongArity (name : String) : Except String Data.Reply :=
  .error s!"ERR wrong number of arguments for '{name}' command"
private def idError : Except String Data.Reply := .error "ERR Invalid stream ID specified as stream command argument"
private def typeError : Except String Data.Reply := .error "WRONGTYPE Operation against a key holding the wrong kind of value"
private def syntaxError : Except String Data.Reply := .error "ERR syntax error"
private def numberError : Except String Data.Reply := .error "ERR value is not an integer or out of range"
private def negativeTrim : Except String Data.Reply := .error "ERR The MAXLEN argument must be >= 0."
private def zero : Except String Data.Reply := .ok (.integer 0)
private def shortRange := [ascii "XRANGE", stable, ascii "5", ascii "5"]
private def shortTrim := [ascii "XTRIM", stable, ascii "MINID", ascii "5"]
private def noMkShortID := ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "=", "1", "1", "f", "v"]
private def repeatedNoMk :=
  ["XADD", "absent", "MINID", "=", "0-0", "NOMKSTREAM", "NOMKSTREAM", "1-0", "f", "v"]
private def seededRange : Data.Reply := .array [seedEntry.reply]

private def boundaries : List Boundary :=
  [boundary ["XLEN"] (.wrongArity .xlen) (wrongArity "xlen"),
   boundary ["XLEN", "stable", "extra"] (.wrongArity .xlen) (wrongArity "xlen"),
   boundary ["XDEL", "stable"] (.wrongArity .xdel) (wrongArity "xdel"),
   boundary ["XDEL", "stable", "5-0", "bad"] .invalidID idError,
   boundary ["XDEL", "stable", "-"] .invalidID idError,
   boundary ["XDEL", "stable", "4"] .invalidID (.ok (.integer 0)),
   boundary ["XDEL", "stable", "04-0"] .invalidID (.ok (.integer 0)),
   boundary ["XDEL", "stable", "18446744073709551616-0"] .invalidID idError,
   boundary ["XDEL", "absent", "bad"] .invalidID (.ok (.integer 0)),
   boundary ["XADD", "wrong", "1-0", "f"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "1-0", "f", "v", "f"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "1", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "01-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", " 1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "1-+0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "1--0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "1-", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "1-*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "ACKED", "1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "IDMP", "p", "i", "*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "+", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "18446744073709551616-0", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "1-18446744073709551616", "f", "v"] .invalidID idError,
   ([ascii "XADD", wrong, ascii "1-0" ++ [0, 255], a, b], .invalidID, typeError),
   boundary ["XRANGE", "stable", "-"] (.wrongArity .xrange) (wrongArity "xrange"),
   (shortRange, .invalidID, .ok seededRange),
   boundary ["XRANGE", "stable", "(5-0", "+"] .invalidID (.ok (.array [])),
   boundary ["XREVRANGE", "stable", "+", "(18446744073709551615-18446744073709551615"]
     .invalidID (.error "ERR invalid start ID for the interval"),
   boundary ["XRANGE", "stable", "-", "(0-0"] .invalidID (.error "ERR invalid end ID for the interval"),
   boundary ["XRANGE", "stable", "(", "-"] .invalidID idError,
   boundary ["XRANGE", "stable", "-", "(+"] .invalidID idError,
   boundary ["XRANGE", "stable", "-", "+", "COUNT", "0", "COUNT", "1"] .rangeOptions (.ok seededRange),
   boundary ["XRANGE", "stable", "-", "+", "COUNT", "+1"] .rangeInteger numberError,
   boundary ["XRANGE", "stable", "-", "+", "COUNT", "-0"] .rangeInteger numberError,
   boundary ["XRANGE", "stable", "-", "+", "COUNT", "01"] .rangeInteger numberError,
   boundary ["XRANGE", "wrong", "-", "+", "COUNT", "9223372036854775808"] .rangeInteger numberError,
   boundary ["XREVRANGE", "absent", "+", "-", "COUNT", "-9223372036854775809"] .rangeInteger numberError,
   boundary ["XREVRANGE", "stable", "+", "-", "COUNT"] .rangeOptions syntaxError,
   boundary ["XRANGE", "stable", "-", "+", "OTHER", "1"] .rangeOptions syntaxError,
   ([ascii "XRANGE", stable, ascii "-", ascii "+", ascii "COUNT" ++ [0, 255], ascii "1"],
     .rangeOptions, .ok seededRange)]

private def trimBoundaries : List Boundary :=
  [boundary ["XTRIM", "wrong", "MAXLEN"] (.wrongArity .xtrim) (wrongArity "xtrim"),
   boundary ["XTRIM", "wrong", "OTHER", "1"] .trimOptions syntaxError,
   boundary ["XTRIM", "wrong", "MAXLEN", "="] .trimInteger numberError,
   boundary ["XTRIM", "wrong", "MAXLEN", "-9223372036854775808"] .trimNegative negativeTrim,
   boundary ["XTRIM", "absent", "MAXLEN", "=", "-1"] .trimNegative negativeTrim,
   boundary ["XTRIM", "wrong", "MAXLEN", "9223372036854775808"] .trimInteger numberError,
   boundary ["XTRIM", "absent", "MAXLEN", "-9223372036854775809"] .trimInteger numberError,
   boundary ["XTRIM", "wrong", "MAXLEN", "-0"] .trimInteger numberError,
   boundary ["XTRIM", "absent", "MAXLEN", "+1"] .trimInteger numberError,
   boundary ["XTRIM", "wrong", "MAXLEN", "01"] .trimInteger numberError,
   boundary ["XTRIM", "absent", "MAXLEN", " 1"] .trimInteger numberError,
   ([ascii "XTRIM", wrong, ascii "MAXLEN", ascii "1" ++ [0, 255]], .trimInteger, numberError),
   boundary ["XTRIM", "wrong", "MAXLEN", "1", "MINID", "0-0"] .trimOptions
     (.error "ERR syntax error, MAXLEN and MINID options at the same time are not compatible"),
   boundary ["XTRIM", "wrong", "MAXLEN", "1", "LIMIT", "0"] .trimOptions
     (.error "ERR syntax error, LIMIT cannot be used without the special ~ option"),
   boundary ["XTRIM", "wrong", "MAXLEN", "1", "LIMIT", "bad"] .trimOptions numberError,
   boundary ["XTRIM", "wrong", "MAXLEN", "bad", "LIMIT", "0"] .trimOptions numberError,
   boundary ["XTRIM", "stable", "MAXLEN", "~", "1", "LIMIT", "0"] .trimOptions zero,
   boundary ["XTRIM", "stable", "KEEPREF", "MAXLEN", "1"] .trimOptions zero,
   boundary ["XTRIM", "stable", "MAXLEN", "1", "DELREF"] .trimOptions zero,
   boundary ["XTRIM", "stable", "MINID", "0-0", "ACKED"] .trimOptions zero,
   ([ascii "XTRIM", stable, ascii "MAXLEN" ++ [0, 255], ascii "1"], .trimOptions, zero),
   ([ascii "XTRIM", stable, ascii "MAXLEN", ascii "=" ++ [0, 255], ascii "1"], .trimOptions, zero),
   boundary ["XTRIM", "wrong", "MINID", "="] .invalidID idError,
   boundary ["XTRIM", "wrong", "MINID", "=", "="] .invalidID idError,
   boundary ["XTRIM", "wrong", "MINID", "bad", "MAXLEN", "0"] .trimOptions idError,
   boundary ["XTRIM", "absent", "MINID", "-"] .invalidID idError,
   boundary ["XTRIM", "wrong", "MINID", "+"] .invalidID idError,
   boundary ["XTRIM", "wrong", "MINID", "*"] .invalidID idError,
   boundary ["XTRIM", "absent", "MINID", "5-*"] .invalidID idError,
   boundary ["XTRIM", "wrong", "MINID", "(5-0"] .invalidID idError,
   boundary ["XTRIM", "wrong", "MINID", "18446744073709551616-0"] .invalidID idError,
   boundary ["XTRIM", "absent", "MINID", "5-18446744073709551616"] .invalidID idError,
   (shortTrim, .invalidID, zero),
   boundary ["XTRIM", "stable", "MINID", "05-0"] .invalidID zero,
   boundary ["XTRIM", "stable", "MINID", "+5-0"] .invalidID zero,
   boundary ["XTRIM", "stable", "MINID", "5-+0"] .invalidID zero,
   boundary ["XTRIM", "stable", "MINID", " 5-0"] .invalidID zero,
   ([ascii "XTRIM", stable, ascii "MINID", ascii "5-0" ++ [0, 255]], .invalidID, zero)]

private def addTrimBoundaries : List Boundary :=
  [boundary ["XADD", "wrong", "MAXLEN", "="] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "MAXLEN", "=", "1"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "MINID", "=", "1-0"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "MAXLEN", "bad", "bogus"] .trimInteger numberError,
   boundary ["XADD", "absent", "MAXLEN", "=", "-1", "bogus", "f", "v"] .trimNegative negativeTrim,
   boundary ["XADD", "wrong", "MAXLEN", "9223372036854775808", "0-0", "f", "v"] .trimInteger numberError,
   boundary ["XADD", "wrong", "MAXLEN", "01", "1-0", "f", "v"] .trimInteger numberError,
   boundary ["XADD", "wrong", "MINID", "bad", "bogus"] .invalidID idError,
   boundary ["XADD", "wrong", "MINID", "18446744073709551616-0", "0-0", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "MINID", "=", "+", "1-0", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "MINID", "=", "5-*", "1-0", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "MINID", "5", "1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MINID", "05-0", "1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MINID", "0-0", "bogus"] .invalidID idError,
   boundary ["XADD", "wrong", "MAXLEN", "1", "01-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MAXLEN", "0", "0-0"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "MINID", "0-0", "0-0", "f"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "absent", "MINID", "0-0", "0-0", "f", "v", "f"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "MAXLEN", "1", "LIMIT", "0", "1-0", "f", "v"] .invalidID
     (.error "ERR syntax error, LIMIT cannot be used without the special ~ option"),
   boundary ["XADD", "wrong", "MAXLEN", "bad", "LIMIT", "0", "1-0", "f", "v"] .trimInteger numberError,
   boundary ["XADD", "wrong", "MINID", "0-0", "MAXLEN", "1", "1-0", "f", "v"] .invalidID
     (.error "ERR syntax error, MAXLEN and MINID options at the same time are not compatible"),
   boundary ["XADD", "wrong", "MAXLEN", "1", "MAXLEN", "0", "1-0", "f", "v"] .invalidID
     (.error "ERR syntax error, MAXLEN and MINID options at the same time are not compatible"),
   boundary ["XADD", "wrong", "MAXLEN", "~", "1", "1-0", "f", "v"] .trimInteger typeError,
   boundary ["XADD", "wrong", "MINID", "~", "0-0", "1-0", "f", "v"] .invalidID typeError,
   ([ascii "XADD", wrong, ascii "MAXLEN" ++ [0, 255], ascii "1", ascii "1-0", a, b], .invalidID, typeError),
   ([ascii "XADD", wrong, ascii "MAXLEN", ascii "=" ++ [0, 255], ascii "1", ascii "1-0", a, b],
     .trimInteger, typeError),
   ([ascii "XADD", wrong, ascii "MINID", ascii "0-0" ++ [0, 255], ascii "1-0", a, b], .invalidID, typeError),
   boundary ["XADD", "wrong", "KEEPREF", "MAXLEN", "1", "1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MAXLEN", "1", "DELREF", "1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MINID", "0-0", "ACKED", "1-0", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MAXLEN", "1", "*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MINID", "0-0", "1-*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "MAXLEN", "1", "IDMP", "p", "i", "*", "f", "v"] .invalidID typeError,
   boundary ["XADD", "wrong", "IDMPAUTO", "p", "MINID", "0-0", "*", "f", "v"] .invalidID typeError]

private def noMkBoundaries : List Boundary :=
  [boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "="] .trimInteger numberError,
   boundary ["XADD", "absent", "NOMKSTREAM", "MINID", "="] .invalidID idError,
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "=", "1"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "-1", "bad"] .trimNegative negativeTrim,
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "9223372036854775808", "0-0", "f", "v"]
     .trimInteger numberError,
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "01", "1-0", "f", "v"] .trimInteger numberError,
   boundary ["XADD", "wrong", "NOMKSTREAM", "MINID", "18446744073709551616-0", "0-0", "f", "v"]
     .invalidID idError,
   boundary ["XADD", "absent", "NOMKSTREAM", "MINID", "1-*", "0-0", "f", "v"] .invalidID idError,
   boundary ["XADD", "absent", "NOMKSTREAM", "MINID", "1", "1-0", "f", "v"] .invalidID (.ok .null),
   boundary noMkShortID .invalidID (.ok .null),
   boundary repeatedNoMk .invalidID (.ok .null),
   boundary ["XADD", "absent", "NOMKSTREAM", "MINID", "0-0", "bad", "f"] .invalidID idError,
   boundary ["XADD", "absent", "NOMKSTREAM", "MINID", "0-0", "0-0", "f"]
     (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "~", "1", "1-0", "f", "v"] .trimInteger (.ok .null),
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "1", "LIMIT", "0", "1-0", "f", "v"] .invalidID
     (.error "ERR syntax error, LIMIT cannot be used without the special ~ option"),
   boundary ["XADD", "absent", "NOMKSTREAM", "MINID", "0-0", "MAXLEN", "1", "1-0", "f", "v"] .invalidID
     (.error "ERR syntax error, MAXLEN and MINID options at the same time are not compatible"),
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "1", "KEEPREF", "1-0", "f", "v"] .invalidID (.ok .null),
   boundary ["XADD", "absent", "NOMKSTREAM", "NOMKSTREAM", "MINID", "0-0", "1-0", "f", "v"]
     .invalidID (.ok .null),
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "1", "*", "f", "v"] .invalidID (.ok .null),
   boundary ["XADD", "absent", "NOMKSTREAM", "MINID", "0-0", "1-*", "f", "v"] .invalidID (.ok .null),
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "1", "IDMP", "p", "i", "*", "f", "v"]
     .invalidID (.ok .null),
   ([ascii "XADD", absent, ascii "NOMKSTREAM" ++ [0, 255], ascii "MAXLEN", ascii "1", ascii "1-0", a, b],
     .invalidID, .ok .null),
   ([ascii "XADD", absent, ascii "NOMKSTREAM", ascii "MINID" ++ [0, 255], ascii "0-0", ascii "1-0", a, b],
     .invalidID, .ok .null),
   ([ascii "XADD", absent, ascii "NOMKSTREAM", ascii "MAXLEN", ascii "=" ++ [0, 255],
     ascii "1", ascii "1-0", a, b], .trimInteger, .ok .null)]

private def noMkstreamOrderBoundaries : List Boundary :=
  [boundary ["XADD", "wrong", "NOMKSTREAM", "bad"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "NOMKSTREAM", "bad", "f"] .invalidID idError,
   boundary ["XADD", "wrong", "NOMKSTREAM", "0-0", "f"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "NOMKSTREAM", "0-0", "f", "v", "LIMIT"]
     (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "absent", "NOMKSTREAM", "1", "f", "v"] .invalidID (.ok .null),
   boundary ["XADD", "absent", "NOMKSTREAM", "*", "f", "v"] .invalidID (.ok .null),
   boundary ["XADD", "absent", "NOMKSTREAM", "1-*", "f", "v"] .invalidID (.ok .null),
   boundary ["XADD", "wrong", "MAXLEN", "=", "NOMKSTREAM", "1-0", "f", "v"] .trimInteger numberError,
   boundary ["XADD", "wrong", "MAXLEN", "-1", "NOMKSTREAM", "bad", "f", "v"] .trimNegative negativeTrim,
   boundary ["XADD", "wrong", "MINID", "bad", "NOMKSTREAM", "0-0", "f", "v"] .invalidID idError,
   boundary ["XADD", "wrong", "MINID", "0-0", "NOMKSTREAM"] (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "wrong", "MINID", "0-0", "NOMKSTREAM", "bad", "f"] .invalidID idError,
   boundary ["XADD", "wrong", "MINID", "0-0", "NOMKSTREAM", "0-0", "f"]
     (.wrongArity .xadd) (wrongArity "xadd"),
   boundary ["XADD", "absent", "MAXLEN", "1", "NOMKSTREAM", "MAXLEN", "2", "1-0", "f", "v"] .invalidID
     (.error "ERR syntax error, MAXLEN and MINID options at the same time are not compatible"),
   boundary ["XADD", "absent", "MINID", "0-0", "NOMKSTREAM", "MAXLEN", "2", "1-0", "f", "v"] .invalidID
     (.error "ERR syntax error, MAXLEN and MINID options at the same time are not compatible"),
   boundary ["XADD", "absent", "NOMKSTREAM", "MAXLEN", "1", "NOMKSTREAM", "1-0", "f", "v"]
     .invalidID (.ok .null),
   boundary ["XADD", "absent", "MAXLEN", "1", "NOMKSTREAM", "LIMIT", "0", "1-0", "f", "v"]
     .invalidID (.error "ERR syntax error, LIMIT cannot be used without the special ~ option"),
   boundary ["XADD", "absent", "MAXLEN", "~", "1", "NOMKSTREAM", "1-0", "f", "v"] .trimInteger (.ok .null),
   boundary ["XADD", "absent", "MAXLEN", "1", "NOMKSTREAM", "KEEPREF", "1-0", "f", "v"]
     .invalidID (.ok .null),
   ([ascii "XADD", absent, ascii "MAXLEN", ascii "1", ascii "NOMKSTREAM" ++ [0, 255], ascii "1-0", a, b],
     .invalidID, .ok .null)]

private def allBoundaries := boundaries ++ trimBoundaries ++ addTrimBoundaries ++ noMkBoundaries ++ noMkstreamOrderBoundaries

private def boundaryMatches (inline : Bool) (item : Boundary) : Bool :=
  match WireHistory.Streams.decodeFrame (frame inline item.1 ++ readBytes inline) with
  | .ok (.error (.inr reason), rest) => reason == item.2.1 && rest == readBytes inline
  | _ => false

private theorem boundaryMatches_sound {inline : Bool} {item : Boundary}
    (h : boundaryMatches inline item = true) :
    WireHistory.Streams.decodeFrame (frame inline item.1 ++ readBytes inline) =
      .ok (.error (.inr item.2.1), readBytes inline) := by
  unfold boundaryMatches at h
  split at h
  · rename_i reason rest decoded
    obtain ⟨reasonEq, restEq⟩ := Bool.and_eq_true_iff.mp h
    rw [decoded, beq_iff_eq.mp reasonEq, beq_iff_eq.mp restEq]
  · cases h

set_option maxHeartbeats 8000000 in
theorem rejectionBoundaries (inline : Bool) :
    ∀ item ∈ allBoundaries,
      WireHistory.Streams.decodeFrame (frame inline item.1 ++ readBytes inline) =
        .ok (.error (.inr item.2.1), readBytes inline) := by
  have checked : boundaries.all (boundaryMatches inline) = true := by cases inline <;> cbv
  have checkedTrim : trimBoundaries.all (boundaryMatches inline) = true := by cases inline <;> cbv
  have checkedAddTrim : addTrimBoundaries.all (boundaryMatches inline) = true := by cases inline <;> cbv
  have checkedNoMk : noMkBoundaries.all (boundaryMatches inline) = true := by cases inline <;> cbv
  have checkedOrder : noMkstreamOrderBoundaries.all (boundaryMatches inline) = true := by
    cases inline <;> cbv
  apply fun item member => boundaryMatches_sound (List.all_eq_true.mp ?_ item member)
  simp [allBoundaries, List.all_append, checked, checkedTrim, checkedAddTrim, checkedNoMk, checkedOrder]

private def rejectedQueue (inline : Bool) (argv : List Bytes) :=
  multiBytes inline ++ frame inline argv ++ execBytes inline

private def oneQueuedSlot : Layout := .transaction [] multiSlot [⟨101, 2, 3⟩] ⟨300, 4, 5⟩ []

theorem framingAndExecRejection (inline : Bool) :
    WireHistory.Streams.decodeFrame (ascii "*3\r\n$4\r\nXADD\r\n") = .error .incomplete ∧
    decodeClient ⟨0, rejectedQueue inline shortRange, oneQueuedSlot⟩ = none ∧
    decodeClient ⟨0, rejectedQueue inline shortTrim, oneQueuedSlot⟩ = none ∧
    decodeClient ⟨0, rejectedQueue inline (noMkShortID.map ascii), oneQueuedSlot⟩ = none ∧
    decodeClient ⟨0, rejectedQueue inline (repeatedNoMk.map ascii), oneQueuedSlot⟩ = none := by
  cases inline <;> cbv

theorem excludedRoutes :
    let names := ["XINFO", "XSETID", "XGROUP", "XREAD", "XREADGROUP", "XDELEX", "XACKDEL"]
    let argv := (names.map fun name => [ascii name, stable]) ++ [[ascii "XLEN" ++ [0], stable]]
    argv.all (fun args => (StreamArgv.decode args).isNone &&
      (WireHistory.Streams.decode args).toOption.isNone) = true := by cbv

/-! ## Generated-aware `<ms>-*` replay

Exercise `decodeGenerated` and `wireReplayGenerated` with canonical generated milliseconds
XADD. Starting from `postMinEnding false`:
- `maxKey` has `[fourteenth]` with `lastGenerated = ⟨5, 1⟩`
- `absent` is not present
- `wrong` has a string
- `binary` has `[]` with `lastGenerated = ID.max` (exhausted)

The operations mix generated and explicit-ID commands through the same decoder and step
function, checking both request encodings, the advancing and same-ms sequence derivation,
the non-increasing rejection for earlier ms, wrong-type, NOMKSTREAM null on a missing key,
0-1 derived on 0-*, and exhaustion. -/

private def genEntry (id : Data.Stream.ID) : Entry := { third with id }

private def genAdd (key : Key) (msToken : Bytes) (uv : UInt64) (reply : Response) : Call :=
  ⟨[ascii "xAdD", key, msToken, b, a],
    .inr (.generated key uv (b, a) [] false), reply⟩

private def genAddNoMk (key : Key) (msToken : Bytes) (uv : UInt64) (reply : Response) : Call :=
  ⟨[ascii "xAdD", key, ascii "nOmKsTrEaM", msToken, b, a],
    .inr (.generated key uv (b, a) [] true), reply⟩

private def genOps1 := keep (postMinEnding false) maxKey
  [fourteenth, genEntry ⟨6, 0⟩] ⟨6, 0⟩
private def genOps2 := keep genOps1 maxKey
  [fourteenth, genEntry ⟨6, 0⟩, genEntry ⟨6, 1⟩] ⟨6, 1⟩
private def genOps3 := keep genOps2 absent [genEntry ⟨0, 1⟩] ⟨0, 1⟩
private def genOps4 := keep genOps3 absent [genEntry ⟨0, 1⟩, genEntry ⟨0, 2⟩] ⟨0, 2⟩
private def genOps5 := keep genOps4 absent [] ⟨0, 2⟩
private def genFinal := keep genOps5 absent [genEntry ⟨0, 3⟩] ⟨0, 3⟩

private def generatedOperations : List Call :=
  [-- 0: advancing ms on existing stream (5-1 → 6-0)
   genAdd maxKey (ascii "6-*") 6 (.ok (ID.reply ⟨6, 0⟩)),
   -- 1: same ms, incrementing seq (6-0 → 6-1)
   genAdd maxKey (ascii "6-*") 6 (.ok (ID.reply ⟨6, 1⟩)),
   -- 2: earlier ms → non-increasing
   genAdd maxKey (ascii "5-*") 5 (.error .streamIDNotIncreasing),
   -- 3: wrong type
   genAdd wrong (ascii "7-*") 7 (.error .wrongType),
   -- 4: NOMKSTREAM on missing key → null
   genAddNoMk absent (ascii "1-*") 1 (.ok .null),
   -- 5: 0-* on missing key → derives 0-1
   genAdd absent (ascii "0-*") 0 (.ok (ID.reply ⟨0, 1⟩)),
   -- 6: 0-* on existing (0-1 → 0-2)
   genAdd absent (ascii "0-*") 0 (.ok (ID.reply ⟨0, 2⟩)),
   -- 7: exhausted key (binary at ID.max)
   genAdd binary (ascii "999-*") 999 (.error .streamIDExhausted),
   -- 8: XLEN maxKey → 3 entries
   lens maxKey (int 3),
   -- 9: XRANGE maxKey - + → all entries
   allRange maxKey none false (rows [fourteenth, genEntry ⟨6, 0⟩, genEntry ⟨6, 1⟩]),
   -- 10: XDEL absent to drain and retain last ID
   del absent ⟨0, 1⟩ [⟨0, 2⟩] (int 2),
   -- 11: 0-* on drained key (retained 0-2 → 0-3)
   genAdd absent (ascii "0-*") 0 (.ok (ID.reply ⟨0, 3⟩)),
   -- 12: XLEN absent → 1
   lens absent (int 1)]

private def genSlots : List Slot :=
  generatedOperations.mapIdx fun i _ => ⟨500 + 3 * i, 2 + 2 * i, 3 + 2 * i⟩
private def genCalls : History Request :=
  (genSlots.zip generatedOperations).map fun (slot, command) => invoke 0 slot command.request
private def genReplies : List Response := generatedOperations.map Call.reply
private def genBytes (inline : Bool) : Bytes :=
  generatedOperations.flatMap (frame inline ∘ Call.argv)
private def genExecSlot : Slot :=
  ⟨700, 2 + 2 * generatedOperations.length, 3 + 2 * generatedOperations.length⟩
private def genBatch : Batch Request := ⟨multiSlot, genCalls, genExecSlot⟩
private def genTransaction (inline : Bool) : ClientLog :=
  ⟨0, multiBytes inline ++ genBytes inline ++ execBytes inline,
    .transaction [] multiSlot genSlots genExecSlot []⟩

private def genReplyAt (id : Nat) : Response :=
  ((genSlots.zip genReplies).find? fun (slot, _) => slot.id == id).map Prod.snd |>.getD (.ok .null)

private def genExecReplyAt (id : Nat) : FrameReply :=
  if id == multiSlot.id then .multiOK
  else if id == genExecSlot.id then .exec genReplies
  else .queued

private def genExecHistory : Completed Action ActionReply :=
  ⟨[genBatch.call 0], FrameReply.actionReply ∘ genExecReplyAt⟩

set_option maxHeartbeats 8000000 in
private theorem genDecodedLogGenerated (inline : Bool) :
    WireHistory.Streams.decodeLogGenerated 0 (genBytes inline) genSlots = some genCalls := by
  cases inline <;> cbv

set_option maxHeartbeats 8000000 in
private theorem genFifoLegal :
    State.Legal (WireHistory.Streams.atomic limits) (postMinEnding false)
      (batchLog genBatch.fifo genReplies) genFinal := by
  refine ⟨genOps1, ?s0, genOps2, ?s1, genOps2, ?s2, genOps2, ?s3,
    genOps2, ?s4, genOps3, ?s5, genOps4, ?s6, genOps4, ?s7,
    genOps4, ?s8, genOps4, ?s9, genOps5, ?s10, genFinal, ?s11,
    genFinal, ?s12, rfl⟩
  case s0 => rfl
  case s1 => rfl
  case s2 => rfl
  case s3 => rfl
  case s4 => rfl
  case s5 => rfl
  case s6 => rfl
  case s7 => rfl
  case s8 => rfl
  case s9 => rfl
  case s10 => rfl
  case s11 => rfl
  case s12 => rfl

set_option maxHeartbeats 8000000 in
/-- Generated-aware unbatched replay from `postMinEnding false` through all 13 generated
operations, exercising both encoding orientations. -/
theorem generatedUnbatchedReplay (inline : Bool) :
    ∃ choices, WireHistory.Streams.wireReplayGenerated limits (postMinEnding false)
      [⟨0, genBytes inline, genSlots⟩] genReplyAt choices
      (serialLog genReplyAt genCalls, genFinal) := by
  apply (WireHistory.wireOutcomesWith_iff _ _
    (WireHistory.Streams.observedStep_eq limits) ..).mpr
  refine ⟨⟨genCalls, genReplyAt⟩, ?_, genCalls, ?_, rfl, ?_, genFifoLegal⟩
  · have decoded := genDecodedLogGenerated inline
    have ordered : genSlots.Pairwise (fun a b => a.invoked < b.invoked) :=
      of_decide_eq_true (by cbv)
    simp [WireHistory.completeWithAt, ordered, decoded, bind, Option.bind, pure]
  · have scheduled : Trace.scSchedule? genCalls (List.replicate generatedOperations.length 0) =
        some genCalls := by cbv
    exact (Trace.scSchedule_sound scheduled).1
  · intro op member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

set_option maxHeartbeats 12000000 in
/-- Generated-aware clean EXEC replay. -/
theorem generatedExecReplay (inline : Bool) :
    wireReplayGenerated limits (postMinEnding false) [genTransaction inline] genExecReplyAt [0]
      (serialLog genExecHistory.reply [genBatch.call 0], genFinal) := by
  refine ⟨genExecHistory, ?complete, ?replay⟩
  case complete =>
    show WireExec.completeWith WireHistory.Streams.decodeGenerated
      [genTransaction inline] genExecReplyAt = some genExecHistory
    cases inline <;> cbv
  case replay =>
    simp only [WireHistory.Streams.observedStep_eq]
    exact ⟨_, rfl, rfl, .cons ⟨rfl, genFifoLegal⟩ (.nil _)⟩

/-- FIFO origins for generated operations. -/
theorem generatedFifoOrigins :
    (genBatch.occurrences genReplies).map Prod.fst = genSlots.map Slot.id ∧
    ((genBatch.occurrences genReplies).map Prod.snd).map State.Op.req = genBatch.fifo ∧
    ((genBatch.occurrences genReplies).map Prod.snd).map State.Op.resp = genReplies := by
  cbv

/-- Generated XADD occurrences keep their exact FIFO origins and typed requests. -/
theorem generatedOccurrences :
    -- advancing ms (6 > 5): appends
    (genBatch.occurrences genReplies)[0]? =
      some (500, ⟨0, .inr (.generated maxKey 6 (b, a) [] false), .ok (ID.reply ⟨6, 0⟩)⟩) ∧
    -- same ms, seq+1: appends
    (genBatch.occurrences genReplies)[1]? =
      some (503, ⟨1, .inr (.generated maxKey 6 (b, a) [] false), .ok (ID.reply ⟨6, 1⟩)⟩) ∧
    -- earlier ms: non-increasing
    (genBatch.occurrences genReplies)[2]? =
      some (506, ⟨2, .inr (.generated maxKey 5 (b, a) [] false), .error .streamIDNotIncreasing⟩) ∧
    -- wrong type
    (genBatch.occurrences genReplies)[3]? =
      some (509, ⟨3, .inr (.generated wrong 7 (b, a) [] false), .error .wrongType⟩) ∧
    -- NOMKSTREAM null
    (genBatch.occurrences genReplies)[4]? =
      some (512, ⟨4, .inr (.generated absent 1 (b, a) [] true), .ok .null⟩) ∧
    -- 0-* derives 0-1 on missing key
    (genBatch.occurrences genReplies)[5]? =
      some (515, ⟨5, .inr (.generated absent 0 (b, a) [] false), .ok (ID.reply ⟨0, 1⟩)⟩) ∧
    -- exhausted
    (genBatch.occurrences genReplies)[7]? =
      some (521, ⟨7, .inr (.generated binary 999 (b, a) [] false), .error .streamIDExhausted⟩) ∧
    -- retained last ID after drain → 0-3
    (genBatch.occurrences genReplies)[11]? =
      some (533, ⟨11, .inr (.generated absent 0 (b, a) [] false), .ok (ID.reply ⟨0, 3⟩)⟩) := by
  cbv

/-! ### Generated-aware frame rejection with exact nonempty suffix

Demonstrate on the generated-aware frame path a rejected request with exact nonempty suffix,
exercising both inline and RESP2.  Uses a milliseconds token (`6-*`) that enters the generated
decoder's `readEntry` path, which rejects the short payload. -/

/-- A generated-aware boundary: `XADD key 6-*` has wrong arity (needs field + value). -/
private def genBoundary : List Bytes := [ascii "XADD", maxKey, ascii "6-*"]

private def genBoundaryMatches (inline : Bool) : Bool :=
  match WireHistory.Streams.decodeFrameGenerated (frame inline genBoundary ++ readBytes inline) with
  | .ok (.error (.inr reason), rest) => reason == .wrongArity .xadd && rest == readBytes inline
  | _ => false

private theorem genBoundaryMatches_sound {inline : Bool} (h : genBoundaryMatches inline = true) :
    WireHistory.Streams.decodeFrameGenerated (frame inline genBoundary ++ readBytes inline) =
      .ok (.error (.inr (.wrongArity .xadd)), readBytes inline) := by
  unfold genBoundaryMatches at h
  split at h
  · rename_i reason rest decoded
    obtain ⟨reasonEq, restEq⟩ := Bool.and_eq_true_iff.mp h
    rw [decoded, beq_iff_eq.mp reasonEq, beq_iff_eq.mp restEq]
  · cases h

set_option maxHeartbeats 8000000 in
/-- A rejected generated-aware XADD frame with exact nonempty suffix for both inline and RESP2. -/
theorem generatedFrameRejection (inline : Bool) :
    WireHistory.Streams.decodeFrameGenerated (frame inline genBoundary ++ readBytes inline) =
      .ok (.error (.inr (.wrongArity .xadd)), readBytes inline) := by
  apply genBoundaryMatches_sound
  cases inline <;> cbv

public def probeOperations (inline chooseB : Bool) : List (Bytes × Response) :=
  ((operations chooseB ++ exactOperations).map fun item => (frame inline item.argv, item.reply)) ++
    noMkFrames inline

public def probeControls (inline : Bool) : Bytes × Bytes × Bytes :=
  (multiBytes inline, execBytes inline, readBytes inline)
public def probeObservers : Response × Response := (beforeReply, afterReply)

private def keys : List Key := [binary, [], stable, wrong, zkey, pool, flipped, absent, maxKey, minKey]
public def probeInitial : List (Key × Option Data.Value) := keys.map fun key => (key, initial key)
public def probeStore (chooseB : Bool) : List (Key × Option Data.Value) :=
  keys.map fun key => (key, postMinEnding chooseB key)

public def probeGeneratedOperations (inline : Bool) : List (Bytes × Response) :=
  generatedOperations.map fun item => (frame inline item.argv, item.reply)

public def probeGeneratedStore (chooseB : Bool) : List (Key × Option Data.Value) :=
  keys.map fun key => (key,
    if key == pool then postMinEnding chooseB key
    else genFinal key)

public def probeBoundaries (inline : Bool) : List (Bytes × Except String Data.Reply) :=
  allBoundaries.map fun (argv, _, reply) => (frame inline argv ++ readBytes inline, reply)

public def probeRejectedExec (inline : Bool) : List (Bytes × Data.Reply) :=
  [(rejectedQueue inline shortRange ++ readBytes inline, .array [seededRange]),
   (rejectedQueue inline shortTrim ++ readBytes inline, .array [.integer 0]),
   (rejectedQueue inline (noMkShortID.map ascii) ++ readBytes inline, .array [.null]),
   (rejectedQueue inline (repeatedNoMk.map ascii) ++ readBytes inline, .array [.null])]

end Silmaril.Servers.Redis.WireExec.Streams
