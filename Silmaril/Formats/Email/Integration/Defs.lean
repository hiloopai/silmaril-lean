module

public import Silmaril.Formats.Email.Dasl.Thms
public import Silmaril.Formats.Email.CAS.Thms

/-! # Verified email blocks, IMF interpretation and mailbox queries -/

@[expose] public section

namespace Silmaril.Formats.Email.Integration

open Silmaril.Formats.Email.Dasl
open Silmaril.Formats.Dasl.Wire (Cid)

abbrev BlockReader := Cid → Option ByteArray

/-- The IMF adapter chooses its syntax tree and the subset projectable to the DASL mail profile. -/
structure ImfHook (Tree : Type) where
  parse : ByteArray → Option Tree
  project : Tree → Option Mail

variable {Tree Route Tx Id AccountId Name Flags α : Type}

def ImfHook.mail? (hook : ImfHook Tree) (bytes : ByteArray) : Option Mail :=
  (hook.parse bytes).bind hook.project

def ImfHook.parses (hook : ImfHook Tree) : ParseRelation :=
  fun bytes m => hook.mail? bytes = some m

def rawReader (read : BlockReader) : RawReader := fun key => read key.val

/-- Authenticate the bytes returned by the untrusted lookup in the requested codec domain. -/
def verified (read : BlockReader) (cid : Cid) : Option ByteArray :=
  if h : cid.val[1]? = some 0x55 then
    RawCid.resolve? ⟨cid, h⟩ (rawReader read)
  else
    (read cid).filter fun b => decide (WithinSha256Limit b ∧ (NodeCid.ofBlock b).val = cid)

/-- Check that the decoded email object emits precisely the supplied canonical block. -/
def canonicalObject? (b : ByteArray) : Option Object := do
  let obj ← Object.decode? b
  guard (obj.encode? = some b)
  return obj

def objectAt? (read : BlockReader) (key : NodeCid) : Option Object :=
  (verified read key.val).bind canonicalObject?

/-- The message that the stored detail level makes available to header queries. -/
def storedMail (p : Parsed) : Mail :=
  match p.metadata with
  | .core c => c.toMessage
  | .structured m => m

/-- A bare link needs its verified target and a successful interpretation. Either
parsed form exposes its stored view, independently of raw-block availability. -/
def objectMail? (read : BlockReader) (hook : ImfHook Tree) : Object → Option Mail
  | .bare key => (key.resolve? (rawReader read)).bind hook.mail?
  | .parsed p => some (storedMail p)
  | .parsedRaw both => some (storedMail both.parsed)

def content (read : BlockReader) (hook : ImfHook Tree) : CAS.ContentStore Mail :=
  .ofReader (verified read) (fun b => (canonicalObject? b).bind (objectMail? read hook))

/-- Independent observations supplied by a caller for one mailbox snapshot. -/
structure Snapshot (Tree Route Tx Id AccountId Name Flags : Type) where
  read : BlockReader
  hook : ImfHook Tree
  submission : Tx → Option (Schema.Submission CAS.ContentKey Route)
  headerIds : String → List Id
  routeIds : Route → List Id
  accounts : AccountId → Option (Schema.Account Name CAS.ContentKey Flags)

variable (s : Snapshot Tree Route Tx Id AccountId Name Flags)

def Snapshot.index : CAS.Index String Route Int64 String Unit Tx Id :=
  ⟨content s.read s.hook, s.hook.mail?, s.submission, s.headerIds, s.routeIds⟩

def Snapshot.store : Schema.Store AccountId Name CAS.ContentKey (Sum ByteArray Mail) Flags :=
  ⟨s.index.content.lookup, s.accounts⟩

/-- Resolve the complete mailbox location before selecting rows by the placement's key. -/
def Snapshot.atPlacement (loc : Schema.Location AccountId Name) (rows : CAS.ContentKey → List α) : List α :=
  (s.store.placement? loc).toList.flatMap fun p => rows p.message

def Snapshot.senderAt (loc : Schema.Location AccountId Name) (o : CAS.Origin CAS.SenderField Tx) :
    List (CAS.Row (o.Address String Route) Id) :=
  s.atPlacement loc fun key => s.index.senderRows key o

def Snapshot.recipientAt (loc : Schema.Location AccountId Name) (o : CAS.Origin CAS.RecipientField Tx) :
    List (CAS.Row (o.Address String Route) Id) :=
  s.atPlacement loc fun key => s.index.recipientRows key o

end Silmaril.Formats.Email.Integration
