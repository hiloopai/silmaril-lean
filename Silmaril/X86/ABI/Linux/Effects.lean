module

public import Silmaril.X86.ABI.Linux.Rules

/-! Interpret the object rules with an optional result and partial before/after
snapshots. Pointer discovery always uses the original operands. -/

@[expose] public section

namespace Silmaril.X86.ABI.Linux

/-- Linux user_msghdr / compat_msghdr. The native int length and unsigned
flags each occupy a padded word. -/
structure Message where
  name : Nat
  nameLen : Nat
  iov : Nat
  iovLen : Nat
  control : Nat
  controlLen : Nat
  flags : Nat
  deriving Repr, DecidableEq

def Message.parse (m : Mode) (bs : Bytes) : Message :=
  let w := m.pointerBytes
  let field := fun index len => little ((bs.drop (index * w)).take len)
  ⟨field 0 w, field 1 4, field 2 w, field 3 w, field 4 w, field 5 w, field 6 4⟩

namespace Query

variable {s : Signature}

/-- The result may report a larger logical size, e.g. MSG_TRUNC or a
zero-capacity size query. It cannot enlarge the supplied storage. -/
def transferred (q : Query s) (cap : Nat) : Nat := min cap (q.success?.getD cap)

def messageBody (q : Query s) (i : Slot) (receive : Bool) (addr : Nat)
    (hdr : Message) (post : Option Message) (amount : Option Nat)
    (metadata : List Iovec := [⟨addr, 7 * s.mode.pointerBytes⟩]) : Footprint s.mode :=
  let d := if receive then Direction.output else .input
  let reply := post.getD hdr
  let name := if hdr.name == 0 then [] else
    q.object i hdr.name (min hdr.nameLen reply.nameLen) d (.record "sockaddr")
  let data := q.vectors i hdr.iov hdr.iovLen d amount metadata
  -- move_addr_to_user rereads msg_namelen after both data and ancillary
  -- output. The name copy may itself clobber a reported field.
  let aliases := if receive then checkMetadata i metadata
    [⟨hdr.name, if hdr.name == 0 then 0 else hdr.nameLen⟩, ⟨hdr.control, hdr.controlLen⟩]
    else []
  let control := q.object i hdr.control (min hdr.controlLen reply.controlLen) d .bytes
  let missing := receive && q.success?.isSome && post.isNone &&
    (hdr.name != 0 || hdr.controlLen != 0)
  name ++ data ++ control ++ aliases ++ if missing then pending i addr .missingOutput else []

def message (q : Query s) (i : Slot) (receive : Bool) : Footprint s.mode :=
  let addr := q.args.nat i
  q.object i addr (7 * s.mode.pointerBytes) (if receive then .inout else .input)
    (.record "msghdr") fun a =>
      match a.before with
      | none => pending i addr .missingInput
      | some data =>
        let post := if q.success?.isSome then a.after.map (fun bs => Message.parse s.mode bs.val)
          else none
        q.messageBody i receive addr (Message.parse s.mode data.val) post q.success?

/-- Messages are imported in sequence. Earlier writes can change later
headers or iovecs, and later writes (including timeout writeback) can
change earlier reported lengths. Check the whole batch before shortening. -/
def messagePrefix (q : Query s) (receive : Bool) (count : Nat) : Footprint s.mode :=
  let addr := q.args.nat 1
  let w := s.mode.pointerBytes
  let stride := 8 * w
  q.object 1 addr (count * stride) .inout (.array "mmsghdr" stride) fun a =>
    if count > q.limits.elements then pending 1 addr .traversalLimit
    else match a.before with
    | none => pending 1 addr .missingInput
    | some pre =>
      let rows := (List.range count).map fun j =>
        (j * stride, Message.parse s.mode (pre.val.drop (j * stride)))
      let headers : Iovec := ⟨addr, count * stride⟩
      let tables : List Iovec := rows.map fun (_, hdr) => ⟨hdr.iov, hdr.iovLen * (2*w)⟩
      let timeout := q.args.nat 4
      let late := if receive && timeout != 0 then
        checkMetadata 1 [headers] [⟨timeout, Rules.timespec s⟩] else []
      let returned := if q.success?.isSome then a.after else none
      let bodies := rows.flatMap fun (off, hdr) =>
        let post := returned.map fun data => data.val.drop off
        let reply := if receive then post.map (Message.parse s.mode) else none
        let len := post.map fun bs => little ((bs.drop (7 * w)).take 4)
        q.messageBody 1 receive (addr + off) hdr reply len (headers :: tables)
      bodies ++ checkMetadata 1 tables [headers] ++ late ++
        if q.success?.isSome && returned.isNone then pending 1 addr .missingOutput else []

/-- A positive short batch can hide a failure *after* a transfer but
before the counter advances. Keep this entry separate so an inaccessible
next header cannot discard observations of the counted prefix. Its output
length fields are untrusted. Use the entry capacities and flag uncertainty. -/
def possibleMessage (q : Query s) (receive : Bool) (index : Nat) : Footprint s.mode :=
  let stride := 8 * s.mode.pointerBytes
  let p := q.args.nat 1 + index * stride
  pending 1 p (.possibleAttempt index) ++
    q.object 1 p stride .inout (.record "mmsghdr") fun a =>
      if index ≥ q.limits.elements then pending 1 p .traversalLimit
      else
        -- The msghdr can be readable even if the trailing msg_len faults.
        let header := a.before.map Subtype.val <|>
          (q.fetch q.before p (7 * s.mode.pointerBytes)).map Subtype.val
        match header with
        | none => pending 1 p .missingInput
        | some bytes =>
          let hdr := Message.parse s.mode bytes
          q.messageBody 1 receive p hdr (some hdr) none

/-- Linux caps sendmmsg at UIO_MAXIOV. recvmmsg iterates up to vlen. -/
def messageLimit (q : Query s) (receive : Bool) : Nat :=
  if receive then q.args.nat 2 else min (q.args.nat 2) 1024

def messages (q : Query s) (receive : Bool) : Footprint s.mode :=
  let limit := q.messageLimit receive
  let count := q.transferred limit
  q.messagePrefix receive count ++
    if count < limit then q.possibleMessage receive count else []

/-- Reject negative signed counts before using them as lengths. -/
def count (q : Query s) (i : Slot) : Option Nat :=
  if q.args.integer i < 0 then none else some (q.args.nat i)

def extent (q : Query s) : Size → Option Nat
  | .fixed n => some n
  | .count i stride header => (q.count i).map fun n => header + n * stride
  | .transfer i stride header => (q.count i).map fun n => header + q.transferred n * stride
  | .pages i => (q.count i).map fun n => (n + 4095) / 4096
  | .cpuMask =>
    -- compat_get_bitmap rounds the clamped byte count up to four bytes.
    -- The envelope uses the caller's count since cpumask_size is external.
    (q.count 1).map fun n => if s.mode == .i386 then ((n + 3) / 4) * 4 else n
  | .mountId => some (if q.args.nat 4 % 2 == 1 then 8 else 4)
  | .fdset =>
    let w := s.mode.regBits
    (q.count 0).map fun n => ((n + w - 1) / w) * (w / 8)

def layout (field : Field) : Size → Layout
  | .count _ stride 0 | .transfer _ stride 0 => .array field.cType stride
  | _ => .record field.cType

/-- These conditions remove objects ruled out by the operands or outcome.
Other optional regions denote envelopes, including conditional writes. -/
def omitted (q : Query s) (i : Slot) : Bool :=
  match s.name with
  | "file_getattr" | "file_setattr" =>
    i == 1 && q.args.nat i == 0 && q.args.nat 4 &&& 0x1000 != 0
  | "epoll_ctl" => i == 3 && q.args.nat 1 == 2
  | "wait4" | "waitpid" => q.success? == some 0
  | "nanosleep" => i == 1 && q.success?.isSome
  | "clock_nanosleep" | "clock_nanosleep_time64" =>
    i == 3 && (q.success?.isSome || q.args.nat 1 % 2 == 1)
  | _ => false

def mapping (q : Query s) (hint len : Nat) : Footprint s.mode :=
  match q.success? with
  | some addr => virtual s.mode s.name addr len
  | none =>
    if q.result.isSome then [] else [.pending ⟨none, some hint, .resultNeeded⟩]

/-- Pointer and length in a two-word user record. The mask is optional. -/
def maskPair (q : Query s) (i : Slot) : Footprint s.mode :=
  let p := q.args.nat i
  let w := Rules.kernelWord s
  if p == 0 then [] else
  q.object i p (2*w) .input (.record "signal mask and size") fun a =>
    match a.before with
    | none => pending i p .missingInput
    | some bs =>
      let ptr := little (bs.val.take w)
      if ptr == 0 then [] else q.object i ptr (little (bs.val.drop w)) .input (.record "sigset_t")

def sized (q : Query s) (i : Slot) (d : Direction) (off fallback : Nat) : Footprint s.mode :=
  let p := q.args.nat i
  let l := Layout.record (s.field i).cType
  match q.scalar q.before (p + off) 4 with
  | none => q.object i p (off + 4) d l fun _ => pending i p .missingInput
  | some n => q.object i p (max (off + 4) (if n == 0 then fallback else n)) d l

def handle (q : Query s) (i : Slot) (output : Bool) : Footprint s.mode :=
  let p := q.args.nat i
  q.object i p 8 (if output then .inout else .input) (.record "file_handle") fun a =>
    match a.before with
    | none => pending i p .missingInput
    | some bytes =>
      let cap := little (bytes.val.take 4)
      let n := a.after.map fun data => min cap (little (data.val.take 4))
      q.object i (p + 8) (n.getD cap) (if output then .output else .input) .bytes ++
        if output && q.success?.isSome && n.isNone then pending i p .missingOutput else []

def xattr (q : Query s) (get : Bool) : Footprint s.mode :=
  let p := q.args.nat 4
  let size := q.args.nat 5
  if size < 16 then pending 4 p (.external "short xattr_args")
  else q.object 4 p size .input (.record "xattr_args") fun a =>
    match a.before with
    | none => pending 4 p .missingInput
    | some bs =>
      let ptr := little (bs.val.take 8)
      let n := little ((bs.val.drop 8).take 4)
      if get then q.object 4 ptr (q.transferred n) .output .bytes
      else q.object 4 ptr n .input .bytes

def capability (q : Query s) (get : Bool) : Footprint s.mode :=
  let hdr := q.args.nat 0
  let ptr := q.args.nat 1
  q.object 0 hdr 8 .inout (.record "cap_user_header") fun a =>
    if get && ptr == 0 then []
    else match a.before with
    | none => pending 0 hdr .missingInput
    | some bs =>
      let version := little (bs.val.take 4)
      let d := if get then Direction.output else .input
      match version with
      | 0x19980330 => q.object 1 ptr 12 d (.array "cap_user_data" 12)
      | 0x20071026 | 0x20080522 => q.object 1 ptr 24 d (.array "cap_user_data" 12)
      | _ => pending 0 hdr (.command s.name version)

def clone (q : Query s) : Footprint s.mode :=
  let flags := q.args.nat 0
  let child : Slot := if s.mode == .i386 then 4 else 3
  let tid := fun i => q.object i (q.args.nat i) 4 .output (.record "pid_t")
  let parent := if flags &&& 0x101000 != 0 then tid 2 else []
  let child := if flags &&& 0x1000000 != 0 then tid child else []
  let tls := if s.mode == .i386 && flags &&& 0x80000 != 0 then
    q.object 3 (q.args.nat 3) 16 .input (.record "user_desc") else []
  parent ++ child ++ tls

/-- MSG_COPY with IPC_NOWAIT and without MSG_EXCEPT imports up to msgsz
bytes starting at msgp itself. The namespace limit can shorten this read. -/
def msgCopy (q : Query s) : Footprint s.mode :=
  if q.args.nat 4 &&& 0x6800 != 0x4800 then []
  else match q.count 2 with
  | none => pending 1 (q.args.nat 1) .negativeSize
  | some n => q.object 1 (q.args.nat 1) n .input .bytes

/-- The restore token ends at returned base + requested size, before
page rounding. It belongs to the new mapping. Output bytes may be absent
from a snapshot restricted to locations writable at entry. -/
def shadowToken (q : Query s) : Footprint s.mode :=
  if q.args.nat 2 &&& 1 == 0 then []
  else match q.success? with
  | none => [] -- The mapping rule already reports a missing result.
  | some base =>
    let size := q.args.nat 1
    let top := base + size
    if s.mode != .native then external "shadow stack above the compat address limit"
    else if top ≥ s.mode.addressLimit then pending 0 base .overflow
    else if size < 8 || top % 8 != 0 then pending 0 base (.external "invalid restore token extent")
    else q.object 0 (top - 8) 8 .output (.shadowToken (BitVec.ofNat 64 (top ||| 1)))

def applyRule (q : Query s) : Rule → Footprint s.mode
  | .region i d n optional =>
    let p := q.args.nat i
    if (optional && p == 0) || q.omitted i then []
    else match q.extent n with
    | none => pending i p .negativeSize
    | some size => q.object i p size d (layout (s.field i) n)
  | .path i optional =>
    let p := q.args.nat i
    if (optional && p == 0) || q.omitted i then [] else q.cstring i p
  | .strings i =>
    let p := q.args.nat i
    if p == 0 then [] else q.strings i p q.limits.elements
  | .vectors i n d => q.vectors i (q.args.nat i) (q.args.nat n) d q.success?
  | .socketOutput i len optional =>
    if optional && q.args.nat i == 0 then [] else q.socketOutput i len
  | .message i receive => q.message i receive
  | .messages receive => q.messages receive
  | .mmap false => q.mapping (q.args.nat 0) (q.args.nat 1)
  | .mmap true =>
    let p := q.args.nat 0
    q.object 0 p 24 .input (.record "mmap_arg_struct32") fun a =>
      match a.before with
      | none => pending 0 p .missingInput
      | some bytes => q.mapping (little (bytes.val.take 4)) (little ((bytes.val.drop 4).take 4))
  | .msgCopy => q.msgCopy
  | .shadowToken => q.shadowToken
  | .virtual => virtual s.mode s.name (q.args.nat 0) (q.args.nat 1)
  | .maskPair i => q.maskPair i
  | .sized i d off fallback => q.sized i d off fallback
  | .handle i output => q.handle i output
  | .xattr get => q.xattr get
  | .capability get => q.capability get
  | .command i => [.pending ⟨some i, none, .command s.name (q.args.nat i)⟩]
  | .clone => q.clone
  | .ignored _ => []
  | .external what => external what

/-- Callers can supply refinements without changing the catalogue. Uncovered
pointer operands and potentially partial effects on error remain explicit. -/
def evaluate (q : Query s) (rules : List Rule) : Footprint s.mode :=
  let unresolved := (s.uncovered rules).flatMap fun i =>
    pending i (q.args.nat i) (.external (s.field i).cType)
  let failed := q.result.isSome && q.success?.isNone
  rules.flatMap q.applyRule ++ unresolved ++
    if failed && !rules.isEmpty then [.pending ⟨none, none, .partialOnError⟩] else []

def footprint (q : Query s) : Footprint s.mode := q.evaluate s.rules

end Query
end Silmaril.X86.ABI.Linux
