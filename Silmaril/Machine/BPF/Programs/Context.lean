module

public import Silmaril.Machine.BPF.Programs.Hooks

/-! Selected whole-field accesses in Linux's program-visible layouts on x86-64. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Programs

/-- References are symbolic tokens. Even a four-byte context access can yield a reference. -/
inductive Value where
  | scalar (word : UInt64)
  | ref (token : Nat)
  deriving DecidableEq, Repr

inductive FieldKind where
  | u32 | u64 | ref32 | ref64
  deriving DecidableEq, Repr

def FieldKind.width : FieldKind → Nat
  | .u32 | .ref32 => 4
  | .u64 | .ref64 => 8

def FieldKind.accepts : FieldKind → Value → Bool
  | .u32, .scalar w => w.toNat < 2^32
  | .u64, .scalar _ => true
  | .ref32, .ref _ | .ref64, .ref _ => true
  | _, _ => false

structure Field where
  name : String
  offset : Nat
  kind : FieldKind
  writable : Bool := false
  deriving DecidableEq, Repr

def Field.ro (name : String) (offset : Nat) (kind : FieldKind := .u32) : Field :=
  ⟨name, offset, kind, false⟩

def Field.rw (name : String) (offset : Nat) : Field :=
  ⟨name, offset, .u32, true⟩

/-- Exact, aligned whole-slot requests only. The first field at an offset is authoritative. -/
def field? (fields : List Field) (offset width : Nat) : Option Field := do
  let f ← fields.find? (·.offset == offset)
  if width = f.kind.width ∧ offset % width = 0 then some f else none

def skbFields (p : ProgType) : List Field :=
  let packet := [Field.ro "data" 76 .ref32, Field.ro "data_end" 80 .ref32]
  if p = .flowDissector then packet ++ [.ro "flow_keys" 144 .ref64] else
  let tc := p == .schedCls || p == .schedAct
  let writeMark := p != .socketFilter && p != .skSkb
  let cb := (List.range 5).map fun i =>
    Field.mk s!"cb[{i}]" (48 + i * 4) .u32 (p != .skSkb)
  [Field.ro "len" 0, ⟨"mark", 8, .u32, writeMark⟩, .ro "protocol" 16,
   ⟨"priority", 32, .u32, p != .socketFilter⟩, .ro "ifindex" 40] ++ cb ++
    (if tc then [.rw "tc_classid" 72] else []) ++
    (if p = .socketFilter ∨ p = .cgroupSkb then [] else packet)

def sockAddrFields (h : Hook) : List Field :=
  let base := [Field.ro "user_family" 0, .ro "family" 28, .ro "sk" 64 .ref64]
  match h.attachType? with
  | some .cgroupInet4Bind | some .cgroupInet4Connect | some .cgroupInet4Getpeername
  | some .cgroupInet4Getsockname | some .cgroupUdp4Sendmsg | some .cgroupUdp4Recvmsg =>
      base ++ [.rw "user_ip4" 4, .rw "user_port" 24]
  | some .cgroupInet6Bind | some .cgroupInet6Connect | some .cgroupInet6Getpeername
  | some .cgroupInet6Getsockname | some .cgroupUdp6Sendmsg | some .cgroupUdp6Recvmsg =>
      base ++ [.rw "user_port" 24] ++
        (List.range 4).map fun i => Field.rw s!"user_ip6[{i}]" (8 + i * 4)
  | _ => base

/-- Architecture-specific register subset of x86-64 pt_regs. -/
def registerFields : List Field :=
  [.ro "rax" 80 .u64, .ro "rdi" 112 .u64, .ro "rip" 128 .u64]

/-- Supply the event format, BTF/target signature or syscall buffer schema at the
call site. Dynamic schema entries cannot enable writes to static or tracing contexts. -/
def Hook.fields (h : Hook) (schema : List Field := []) : List Field :=
  let ro := schema.map fun f => { f with writable := false }
  match h.contract.context with
  | .skb => skbFields h.contract.progType
  | .xdpMd =>
      [.ro "data" 0 .ref32, .ro "data_end" 4 .ref32, .ro "data_meta" 8 .ref32,
       .ro "ingress_ifindex" 12, .ro "rx_queue_index" 16] ++
        (if h = .attach .xdpDevmap then [.ro "egress_ifindex" 20] else [])
  | .sock =>
      [Field.ro "family" 4, .ro "type" 8, .ro "protocol" 12] ++
        (if h = .attach .cgroupInetSockCreate ∨ h = .attach .cgroupInetSockRelease then
          [.rw "bound_dev_if" 0, .rw "mark" 16, .rw "priority" 20]
        else [.ro "src_port" 44])
  | .sockAddr => sockAddrFields h
  | .sockOps => [.ro "op" 0, .rw "reply" 4, .ro "family" 20]
  | .skMsgMd =>
      [.ro "data" 0 .ref64, .ro "data_end" 8 .ref64, .ro "family" 16, .ro "size" 68]
  | .cgroupDev => [.ro "access_type" 0, .ro "major" 4, .ro "minor" 8]
  | .sysctl => [.ro "write" 0, .rw "file_pos" 4]
  | .sockopt =>
      [Field.ro "sk" 0 .ref64, .ro "optval" 8 .ref64, .ro "optval_end" 16 .ref64,
       .rw "optlen" 32] ++
        (if h = .attach .cgroupSetsockopt then [.rw "level" 24, .rw "optname" 28]
         else [.ro "level" 24, .ro "optname" 28, .rw "retval" 36])
  | .reuseportMd =>
      [.ro "data" 0 .ref64, .ro "data_end" 8 .ref64, .ro "len" 16, .ro "hash" 32,
       .ro "sk" 40 .ref64, .ro "migrating_sk" 48 .ref64]
  | .skLookup =>
      [.ro "sk" 0 .ref64, .ro "family" 8, .ro "protocol" 12, .ro "local_port" 60]
  | .lircSample => [.ro "sample" 0]
  | .nfCtx => [.ro "state" 0 .ref64, .ro "skb" 8 .ref64]
  | .ptRegs => registerFields
  | .perfEventData => registerFields ++ [.ro "sample_period" 168 .u64, .ro "addr" 176 .u64]
  | .eventRecord => ro.filter (·.offset ≥ 8)
  | .rawArgs => ro.filter (·.kind == .u64)
  | .writableRawArgs =>
      Field.ro "args[0]" 0 .ref64 :: ro.filter (fun f => f.offset > 0 && f.kind == .u64)
  | .btfArgs | .iterRecord | .replacementArgs => ro
  | .userBuffer => schema.filter fun f =>
      f.offset + f.kind.width ≤ 65535 && (f.kind == .u32 || f.kind == .u64)

end Silmaril.Machine.BPF.Programs
