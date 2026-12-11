module

public import Silmaril.Elf.Link.Storeld.Preflight.Defs

/-! The direct CLI path of fzakaria/storeld at
70cd3b59a46bb54981a105546c9d83a86f831e6e, loader/main.c.

The memory trace is the LPS loader profile. Error diagnostics, timing and
the argv stack layout are outside that trace. The immutable filesystem and
the preflight format profile govern the successful path. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Upstream

open Silmaril.Process.LPS
open SysLoader (Call DigestFn Op Placement State atOffset word)

structure Options where
  verify : Bool := false
  stats : Bool := false

structure Invocation where
  options : Options
  root : Fs.Path
  args : List Fs.Path

/-- The CLI passes the selected root as argv[0] of the application. -/
def Invocation.appArgv (inv : Invocation) : List Fs.Path := inv.root :: inv.args

def parseFlags (options : Options) : List Fs.Path → Option Invocation
  | [] => none
  | arg :: rest =>
    if arg == DynElf.nm "--verify" then parseFlags { options with verify := true } rest
    else if arg == DynElf.nm "--stats" then parseFlags { options with stats := true } rest
    else if arg == DynElf.nm "--" then
      match rest with
      | [] => none
      | root :: args => some ⟨options, root, args⟩
    else some ⟨options, arg, rest⟩

/-- argv includes the executable name, which CLI mode skips. -/
def parseCli (env argv : List Fs.Path) : Option Invocation :=
  parseFlags ⟨env.contains (DynElf.nm "STORELD_VERIFY=1"),
    env.contains (DynElf.nm "STORELD_STATS=1")⟩ (argv.drop 1)

def wrapperArgs (root : Fs.Path) (args : List Fs.Path) : List Fs.Path :=
  DynElf.nm "storeld-run" :: DynElf.nm "--verify" :: DynElf.nm "--" :: root :: args

/-- The image-table traversal on the preflight format profile. In direct CLI
mode upstream passes NULL as the root's expected hash. The wrapper authenticates
the optional root pin before dispatch. Each reference passes its own hash. -/
def discover (digest : DigestFn) (fs : Fs.FileSystem) (root : Fs.Path) :
    Except Preflight.Error (Preflight.Discovery digest fs) :=
  Preflight.preflightDiscovery digest fs root none

/-- The branches that call die() in main.c exit with 127. The explicit
refusal and invalid-ELF/header branches exit with 126. -/
inductive Failure where
  | usage
  | capacity
  | openFile
  | size
  | probeMap
  | elf
  | digest
  | loadHeaders
  | reserve
  | segmentRange
  | segmentMap
  | bssMap
  | anonymousMap
  | header
  | relrBitmap
  | protect
  | noEntry
  deriving DecidableEq, Repr

def Failure.exitCode : Failure → Nat
  | .usage => 2
  | .elf | .digest | .loadHeaders | .header => 126
  | _ => 127

/-- Syscall-result branches. The C code does not branch on close or munmap.
Successful cleanup operations still occur in the LPS memory trace. -/
def syscallFailure : Call → Option Failure
  | .openat .. => some .openFile
  | .seekEnd _ => some .size
  | .mprotect .. => some .protect
  | .mmap addr _ prot flags fd _ =>
    if addr = 0 ∧ prot = zw PROT_READ ∧ flags = zw MAP_PRIVATE then some .probeMap
    else if flags = zw (MAP_PRIVATE + MAP_ANONYMOUS) then some .reserve
    else if fd = mmapFdNone then some .anonymousMap
    else some .segmentMap
  | .close _ | .munmap .. | .fstat .. => none

/-- Pass 1 of load_one for a fresh path. The Phase 1 format profile gives the
program-header table, file extents, load protections and zero-tail bounds.
The probe operation observes the bytes and hash with no memory effect. -/
def mapImage (node : Node) (location : Placement) : List Op :=
  let len := word node.file.len
  let span := word node.image.maxEnd
  [.path location.path node.image.name, .syscall (.openat location.path false) location.fd,
    .syscall (.seekEnd location.fd) len,
    .syscall (.mmap 0 len (zw PROT_READ) (zw MAP_PRIVATE) location.fd 0) location.probe,
    .probe location.probe node.file node.digest, .syscall (.munmap location.probe len) 0,
    .syscall (.mmap 0 span 0 (zw (MAP_PRIVATE + MAP_ANONYMOUS)) mmapFdNone 0) node.base] ++
    node.image.loads.flatMap (SysLoader.mapLoad node.base location.fd) ++ [.syscall (.close location.fd) 0]

/-- Pass 2 applies the decoded RELR sequence, writes one base per ref slot,
then locks RELRO. Import names and offsets have already been checked. -/
def relocateImage (c : Closure) (i : c.Index) : List Op :=
  let node := c.node i
  let im := node.image
  let relr := im.relrTargets.map (fun addr => Op.relocate (atOffset node.base addr) node.base)
  let writeSlot := fun slot => (c.resolve i slot).map fun target =>
    Op.store (c.slotAddress i slot) (Silmaril.X86.Ext.leBytes (c.node target).base 8)
  let lock := if im.header.relroSize > 0 then
    [.syscall (.mprotect (atOffset node.base im.relro) (word im.header.relroSize) (zw PROT_READ)) 0]
    else []
  relr ++ (List.range im.header.nrefs).filterMap writeSlot ++ lock

def program (c : Closure) (bfs : List c.Index) (place : c.Index → Placement) : List Op :=
  bfs.flatMap (fun i => mapImage (c.node i) (place i)) ++ bfs.flatMap (relocateImage c)

def entryAddress (c : Closure) : Word :=
  let root := c.node c.root
  atOffset root.base root.image.entryOffset

inductive Outcome where
  | exited (status : Nat)
  | entered (entry : Word) (out : State)

/-- A checked syscall can terminate a prefix of the loader program.
For lseek the C condition includes a successful seek shorter than Elf64_Ehdr.
The projected successful LPS profile admits only exact-size seeks. -/
inductive Stops (digest : DigestFn) (s : State) : List Op → Failure → Prop
  | syscall {prior suffix : List Op} {effects : List SyscallEffect} {mid : State}
      {call : Call} {ret : Word} {failure : Failure} {effect : SyscallEffect}
      {next : Model} {events : List Event}
      (ran : SysLoader.Run digest prior effects s mid)
      (branch : syscallFailure call = some failure)
      (result : call.spec (call.input mid.mem) mid.model (.ok effect next events))
      (failed : match call with
        | .seekEnd _ => effect.ret.toInt < 64
        | .mmap .. => effect.ret.toNat ≥ 2 ^ 64 - 4095
        | .mprotect .. => effect.ret ≠ 0
        | _ => effect.ret.toInt < 0) :
      Stops digest s (prior ++ .syscall call ret :: suffix) failure

/-- Direct CLI executions on the admitted filesystem profile. The successful
LPS cleanup calls and the path-string addresses are the projection used by
Phase 2. A failed checked syscall exits before entry. -/
inductive Run (digest : DigestFn) (env argv : List Fs.Path) (c : Closure)
    (bfs : List c.Index) (place : c.Index → Placement) (s : State) :
    Outcome → Prop
  | usage (parsed : parseCli env argv = none) :
      Run digest env argv c bfs place s (.exited 2)
  | stopped {inv : Invocation} {failure : Failure}
      (parsed : parseCli env argv = some inv) (verify : inv.options.verify = true)
      (root : inv.root = ((c.node c.root).image.name : Fs.Path))
      (stops : Stops digest s (program c bfs place) failure) :
      Run digest env argv c bfs place s (.exited failure.exitCode)
  | noEntry {inv : Invocation} {effects : List SyscallEffect} {out : State}
      (parsed : parseCli env argv = some inv) (verify : inv.options.verify = true)
      (root : inv.root = ((c.node c.root).image.name : Fs.Path))
      (ran : SysLoader.Run digest (program c bfs place) effects s out)
      (entry : (c.node c.root).image.header.entry = 0) :
      Run digest env argv c bfs place s (.exited Failure.noEntry.exitCode)
  | entered {inv : Invocation} {effects : List SyscallEffect} {out : State}
      (parsed : parseCli env argv = some inv) (verify : inv.options.verify = true)
      (root : inv.root = ((c.node c.root).image.name : Fs.Path))
      (ran : SysLoader.Run digest (program c bfs place) effects s out)
      (entry : (c.node c.root).image.header.entry ≠ 0) :
      Run digest env argv c bfs place s (.entered (entryAddress c) out)

end Silmaril.Elf.Link.Storeld.Upstream

namespace Silmaril.Elf.Link.Storeld.Wrapper

open Silmaril.Process.LPS
open SysLoader (DigestFn Placement State)
open Preflight (PreflightCert SpanLayout)

inductive Run (digest : DigestFn) (fs : Fs.FileSystem) (root : Fs.Path)
    (pin : Option Digest) (env args : List Fs.Path) (s : State) (keep : Nat → Prop) :
    Upstream.Outcome → Prop
  | rejected {err : Preflight.Error} (checked : Preflight.check digest fs root pin = .error err) :
      Run digest fs root pin env args s keep (.exited err.exitCode)
  | dispatched {cert : PreflightCert digest fs root pin}
      (checked : Preflight.check digest fs root pin = .ok cert)
      (bases : cert.Index → Word) (spans : SpanLayout cert bases)
      (place : (cert.toClosure bases).Index → Placement)
      (placement : SysLoader.PlanPlacement .upstream (cert.toClosure bases) place keep)
      {outcome : Upstream.Outcome}
      (run : Upstream.Run digest env (Upstream.wrapperArgs root args)
        (cert.toClosure bases) (cert.closureOrder bases) place s outcome) :
      Run digest fs root pin env args s keep outcome

end Silmaril.Elf.Link.Storeld.Wrapper
