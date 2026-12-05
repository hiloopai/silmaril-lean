module

public import Silmaril.Elf.Link.Storeld.Loader.Defs
public import Silmaril.Process.LPS.LoaderMm.Defs
public import Silmaril.Process.LPS.LoaderMm.Memory
public import Silmaril.Process.LPS.Sys.FsMeta.Stat
public import Silmaril.Process.LPS.Sys.FsIo.ReadWrite
public import Silmaril.Process.LPS.Sys.Kernel

/-! Successful loader calls, checks and user-mode stores on LPS state and
permissioned process memory. Allocation addresses are trace witnesses. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.SysLoader

open Silmaril.Process (Memory)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (applyMemoryEffect viewByte)
open Silmaril.X86.Link (Blob)

structure State where
  model : Model
  mem : Memory

inductive Call where
  | openat (path : Word) (cloexec : Bool)
  | fstat (fd buf : Word)
  | seekEnd (fd : Word)
  | mmap (addr len prot flags fd off : Word)
  | munmap (addr len : Word)
  | close (fd : Word)
  | mprotect (addr len prot : Word)

def Call.number : Call → Word
  | .openat .. => 257
  | .fstat .. => 5
  | .seekEnd _ => 8
  | .mmap .. => 9
  | .mprotect .. => 10
  | .munmap .. => 11
  | .close _ => 3

def Call.args : Call → List Word
  | .openat p cloexec => [AT_FDCWD, p, if cloexec then zw O_CLOEXEC else 0, 0]
  | .fstat d b => [d, b]
  | .seekEnd d => [d, 0, zw SEEK_END]
  | .mmap a n p f d o => [a, n, p, f, d, o]
  | .munmap a n => [a, n]
  | .close d => [d]
  | .mprotect a n p => [a, n, p]

def Call.spec : Call → Sys SyscallEffect
  | .openat p cloexec => openatStoreSpec AT_FDCWD32 p (if cloexec then zw O_CLOEXEC else 0)
  | .fstat d b => fstatSpecX86 d b
  | .seekEnd d => lseekSpec d 0 (zw SEEK_END)
  | .mmap a n p f d o => mmapLoaderSpec a n p f d o
  | .munmap a n => munmapSpecX86 a n
  | .close d => closeSpec d
  | .mprotect a n p => mprotectLoaderSpec a n p

def Call.input (call : Call) (mem : Memory) : SyscallInput :=
  ⟨call.number, call.args, viewByte mem .read, viewByte mem .write⟩

abbrev DigestFn := List Byte → Digest

inductive Op where
  | syscall (call : Call) (ret : Word)
  | path (addr : Word) (expected : Fs.Path)
  | statSize (addr : Word) (len : Nat)
  | probe (addr : Word) (file : Blob) (digest : Digest)
  | store (addr : Word) (bytes : List Byte)
  | relocate (addr base : Word)

/-- Actual syscall return and effect, or the bytes written by a successful
user-mode store. Pure loader checks emit no effect. -/
inductive Step (digest : DigestFn) : Op → State → SyscallEffect → State → Prop
  | syscall {s : State} {call : Call} {ret : Word}
      {effect : SyscallEffect} {next : Model} {events : List Event}
      (ok : call.spec (call.input s.mem) s.model (.ok effect next events))
      (result : effect.ret = ret) (success : ret.toInt ≥ 0) :
      Step digest (.syscall call ret) s effect ⟨next, applyMemoryEffect s.mem effect⟩
  | path {s : State} {addr : Word} {expected : Fs.Path}
      (read : readCstr (viewByte s.mem .read) addr = .ok expected) :
      Step digest (.path addr expected) s (mkEffect 0 [] []) s
  | statSize {s : State} {addr : Word} {len : Nat} {bytes : List Byte}
      (read : s.mem.readBytes addr.toNat STAT_SIZE_X86.toNat = some bytes)
      (size : statSizeOkX86 len bytes = true)
      (regular : statIsRegX86 bytes = true) :
      Step digest (.statSize addr len) s (mkEffect 0 [] []) s
  | probe {s : State} {addr : Word} {file : Blob} {hash : Digest} {bytes : List Byte}
      (read : s.mem.readBytes addr.toNat file.len = some bytes)
      (fromFile : bytes = file.bytes.toList)
      (checked : checkStoreldWf (Blob.ofBytes bytes.toArray) = true)
      (authenticated : digest bytes = hash) :
      Step digest (.probe addr file hash) s (mkEffect 0 [] []) s
  | store {s : State} {addr : Word} {bytes : List Byte} {mem : Memory}
      (write : s.mem.writeBytes addr.toNat bytes = some mem) :
      Step digest (.store addr bytes) s (mkEffect 0 [(addr, bytes)] []) ⟨s.model, mem⟩
  | relocate {s : State} {addr base : Word} {old : List Byte} {mem : Memory}
      (read : s.mem.readBytes addr.toNat 8 = some old)
      (write : s.mem.writeBytes addr.toNat
        (Silmaril.X86.Ext.leBytes (BitVec.ofNat 64 (Silmaril.X86.Ext.leValue old) + base) 8) = some mem) :
      Step digest (.relocate addr base) s
        (mkEffect 0 [(addr, Silmaril.X86.Ext.leBytes (BitVec.ofNat 64 (Silmaril.X86.Ext.leValue old) + base) 8)] [])
        ⟨s.model, mem⟩

inductive Run (digest : DigestFn) : List Op → List SyscallEffect → State → State → Prop
  | nil (s : State) : Run digest [] [] s s
  | cons {op : Op} {ops : List Op} {effect : SyscallEffect} {effects : List SyscallEffect}
      {s mid out : State}
      (step : Step digest op s effect mid) (rest : Run digest ops effects mid out) :
      Run digest (op :: ops) (effect :: effects) s out

structure Placement where
  path : Word
  fd : Word
  probe : Word
  statbuf : Word

def atOffset (base : Word) (offset : Nat) : Word := base + BitVec.ofNat 64 offset

def word (n : Nat) : Word := BitVec.ofNat 64 n

/-- The page-aligned file mapping includes the rest of its last page. A writable
segment explicitly clears that page's BSS tail, then maps whole anonymous pages. -/
def mapLoad (base fd : Word) (ph : DynElf.Elf.Phdr) : List Op :=
  let start := pageDown ph.vaddr
  let seg := atOffset base start
  let prot := zw (if ph.flags = 5 then PROT_READ + PROT_EXEC else PROT_READ + PROT_WRITE)
  let fixed := zw (MAP_PRIVATE + MAP_FIXED)
  let anon := zw (MAP_PRIVATE + MAP_FIXED + MAP_ANONYMOUS)
  let memEnd := pageUp (ph.vaddr + ph.memsz)
  if ph.memsz = 0 then []
  else if ph.filesz = 0 then
    [.syscall (.mmap seg (word (memEnd - start)) prot anon mmapFdNone 0) seg]
  else
    let tailStart := ph.vaddr + ph.filesz
    let tailEnd := pageUp tailStart
    let fileOff := ph.off - (ph.vaddr - start)
    let fileMap := .syscall (.mmap seg (word (tailEnd - start)) prot fixed fd (word fileOff)) seg
    let tail := if ph.flags = 6 ∧ ph.filesz < ph.memsz ∧ tailStart < tailEnd then
      [.store (atOffset base tailStart) (List.replicate (tailEnd - tailStart) 0)] else []
    let bss := if tailEnd < memEnd then
      let addr := atOffset base tailEnd
      [.syscall (.mmap addr (word (memEnd - tailEnd)) prot anon mmapFdNone 0) addr] else []
    fileMap :: (tail ++ bss)

def finishNode (c : Closure) (i : c.Index) : List Op :=
  let node := c.node i
  let im := node.image
  let relocations := im.relrTargets.map (fun target => Op.relocate (atOffset node.base target) node.base)
  let slots := (List.range im.header.nrefs).filterMap fun slot => do
    let j ← c.resolve i slot
    pure (Op.store (c.slotAddress i slot) (Silmaril.X86.Ext.leBytes (c.node j).base 8))
  let relro := if im.header.relroSize = 0 then [] else
    [.syscall (.mprotect (atOffset node.base im.relro) (word im.header.relroSize) (zw PROT_READ)) 0]
  relocations ++ slots ++ relro

inductive Schedule where
  | topological
  | upstream
  deriving DecidableEq

/-- The topological profile carries an x86-64 stat buffer. The pinned C loader
uses SEEK_END and drops the probe before reserving the image. -/
def mapNode (schedule : Schedule) (node : Node) (p : Placement) : List Op :=
  let len := word node.file.len
  let size := if schedule = .topological then
    [Op.syscall (.fstat p.fd p.statbuf) 0, .statSize p.statbuf node.file.len]
    else [.syscall (.seekEnd p.fd) len]
  let probe :=
    [Op.syscall (.mmap 0 len (zw PROT_READ) (zw MAP_PRIVATE) p.fd 0) p.probe,
      .probe p.probe node.file node.digest]
  let dropProbe := Op.syscall (.munmap p.probe len) 0
  let reserve := Op.syscall
    (.mmap 0 (word node.image.maxEnd) 0 (zw (MAP_PRIVATE + MAP_ANONYMOUS)) mmapFdNone 0) node.base
  let loads := reserve :: node.image.loads.flatMap (mapLoad node.base p.fd)
  [Op.path p.path node.image.name, .syscall (.openat p.path (schedule == .topological)) p.fd] ++ size ++ probe ++
    (if schedule = .topological then loads ++ [dropProbe] else dropProbe :: loads) ++
    [.syscall (.close p.fd) 0]

/-- The upstream ordering is supplied as a witness. Discovery and deduplication
of the BFS list are outside this syscall trace model. -/
def plan (schedule : Schedule) (c : Closure) (order : List c.Index)
    (place : c.Index → Placement) : List Op :=
  match schedule with
  | .topological => (List.finRange c.nodes.size).flatMap fun i =>
      mapNode schedule (c.node i) (place i) ++ finishNode c i
  | .upstream => order.flatMap (fun i => mapNode schedule (c.node i) (place i)) ++
      order.flatMap (finishNode c)

/-- The plan's temporary mutation ranges are clear of every image and
the caller's frame. Path strings are read-only inputs to the trace. -/
structure PlanPlacement (schedule : Schedule) (c : Closure) (place : c.Index → Placement)
    (keep : Nat → Prop) : Prop where
  storePath : ∀ i, normalizedAbsolutePath (c.node i).image.name = true ∧
    referenceAbsolutePath (c.node i).image.name = false
  image : ∀ i a, keep a → ¬ c.InSpan i a
  probe : ∀ i a, (keep a ∨ ∃ j, c.InSpan j a) →
    apart a 1 (place i).probe.toNat (pageUp (c.node i).file.len)
  stat : schedule = .topological → ∀ i a, (keep a ∨ ∃ j, c.InSpan j a) →
    apart a 1 (place i).statbuf.toNat STAT_SIZE_X86.toNat

/-- The upstream two-pass plan visits each node once in each pass. The
topological plan uses the closure's indices directly. -/
def PlanOrder (schedule : Schedule) (c : Closure) (order : List c.Index) : Prop :=
  schedule = .upstream → order.Nodup ∧ ∀ i, i ∈ order

def FilesPresent (c : Closure) (model : Model) : Prop :=
  ∀ i, Fs.lookup model.fsys.image (c.node i).image.name = some (c.node i).file.bytes.toList

end Silmaril.Elf.Link.Storeld.SysLoader
