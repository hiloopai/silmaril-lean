module

public import Silmaril.X86.ABI.SysV.Layout.Defs

/-! LP64 call planning. The cursor tracks the first unused byte, before any
high-address padding. The same code can plan relative to zero or at a concrete
pre-CALL stack pointer. -/

@[expose] public section
namespace Silmaril.X86.ABI.SysV

open Silmaril.Machine.SystemV.Abi

inductive Mode where
  | fixed
  /-- Actual types *after* default argument promotions. -/
  | variadic (extras : List Ty)
  deriving Repr

def Mode.extras : Mode → List Ty
  | .fixed => []
  | .variadic ts => ts

structure Signature where
  named : List Ty
  result : Option Ty := none
  mode : Mode := .fixed
  profile : Profile := {}
  deriving Repr

def Values : List Ty → Type
  | [] => Unit
  | t :: ts => t.Value × Values ts

structure Arguments (s : Signature) where
  named : Values s.named
  extras : Values s.mode.extras

def ResultType : Option Ty → Type
  | none => Unit
  | some t => t.Value

structure ReturnValue (s : Signature) where
  value : ResultType s.result

inductive Source where
  | register (location : Location)
  | memory (address : Nat)
  deriving Repr, DecidableEq

/-- One contiguous slice. Offset and length refer to the object image in
bytes. Vector locations have a separate byte offset within a register. -/
structure Range where
  offset : Nat
  bytes : Nat
  source : Source
  deriving Repr, DecidableEq

def Range.ofChunk (c : Chunk) : Range := ⟨c.offset, c.bytes, .register c.location⟩

/-- The constrained bits of this slice, counted from its low end. -/
def Range.mask (r : Range) (p : Pattern) : Nat :=
  (p.mask >>> (8 * r.offset)) % 2 ^ (8 * r.bytes)

/-- Canonical slice contents alongside the constraint mask. Padding is zero
in the canonical encoding only. -/
def Range.pattern (r : Range) (p : Pattern) : Pattern :=
  ⟨r.mask p, (p.canonical >>> (8 * r.offset)) % 2 ^ (8 * r.bytes)⟩

inductive Place where
  | registers (gp fp : Nat)
  | stack (address : Nat)
  deriving Repr, DecidableEq

structure Allocation where
  object : Object
  place : Place
  deriving Repr, DecidableEq

def Allocation.ranges (a : Allocation) : Except String (List Range) :=
  match a.place with
  | .stack address => .ok [⟨0, a.object.size, .memory address⟩]
  | .registers gp fp => (chunks a.object gpArguments gp fp).map (List.map Range.ofChunk)

def Allocation.alignment (a : Allocation) : Nat :=
  match a.place with | .stack _ => max 8 a.object.align | _ => 1

structure Cursor where
  gp : Nat
  fp : Nat
  overflow : Nat
  deriving Repr, DecidableEq

def Cursor.valid (c : Cursor) : Prop := c.gp ≤ 6 ∧ c.fp ≤ 8
  deriving Decidable

def Cursor.fits (c : Cursor) (named : Bool) (o : Object) : Bool :=
  !memoryClass o && (named || !needsWideVector o) &&
    c.gp + gpCount o ≤ 6 && c.fp + vectorCount o ≤ 8

/-- Test both banks before consuming either. Each spill advances only the
overflow cursor, to the next eightbyte after the entire object. -/
def Cursor.step (c : Cursor) (named : Bool) (o : Object) : Allocation × Cursor :=
  if c.fits named o then
    (⟨o, .registers c.gp c.fp⟩, ⟨c.gp + gpCount o, c.fp + vectorCount o, c.overflow⟩)
  else
    let addr := alignUp c.overflow (max 8 o.align)
    (⟨o, .stack addr⟩, { c with overflow := alignUp (addr + o.size) 8 })

def Cursor.allocate (c : Cursor) (named : Bool) : List Object → List Allocation × Cursor
  | [] => ([], c)
  | o :: rest =>
      let first := c.step named o
      let tail := first.2.allocate named rest
      (first.1 :: tail.1, tail.2)

structure Plan where
  result : Return
  named : List Allocation
  extras : List Allocation
  /-- State just after the named arguments and any hidden result pointer. -/
  start : Cursor
  finish : Cursor
  base : Nat
  variadic : Bool
  deriving Repr, DecidableEq

def Plan.stackAlign (p : Plan) : Nat :=
  (p.named ++ p.extras).foldl (fun n a => max n a.alignment) sysv64.stackAlign

def Plan.stackSize (p : Plan) : Nat := alignUp (p.finish.overflow - p.base) p.stackAlign

def Plan.allowsAL (p : Plan) (al : Nat) : Prop :=
  p.variadic = true → p.finish.fp ≤ al ∧ al ≤ 8
  deriving Decidable

def Ty.object (t : Ty) (profile : Profile) : Except String Object := do
  let o := (← t.layout).object
  unless o.valid do throw "invalid eightbyte classification"
  if needsWideVector o && o.size > profile.vectorBytes then
    throw "wide vector requires matching AVX/AVX512 profile"
  return o

def Ty.extraObject (t : Ty) (profile : Profile) : Except String Object := do
  unless t == t.promote do throw "unnamed actual requires default argument promotion"
  t.object profile

def initialCursor (result : Return) (base : Nat) : Cursor :=
  ⟨match result with | .indirect .. => 1 | _ => 0, 0, base⟩

def planObjects (result : Return) (base : Nat) (variadic : Bool)
    (named extras : List Object) : Plan :=
  let first := (initialCursor result base).allocate true named
  let tail := first.2.allocate false extras
  ⟨result, first.1, tail.1, first.2, tail.2, base, variadic⟩

/-- At base zero, stack addresses are offsets from RSP immediately before
CALL. At entry use base = RSP + 8. Prototypes are assumed in both modes. -/
def Signature.plan (s : Signature) (base : Nat := 0) : Except String Plan := do
  let named ← s.named.mapM (·.object s.profile)
  let extras ← s.mode.extras.mapM (·.extraObject s.profile)
  let result ← planReturn (← s.result.mapM (·.object s.profile))
  let variadic := match s.mode with | .fixed => false | .variadic _ => true
  return planObjects result base variadic named extras

/-- One list per explicit argument. No traversal of pointer targets. -/
def Plan.argumentRanges (p : Plan) : Except String (List (List Range)) :=
  (p.named ++ p.extras).mapM Allocation.ranges

/-- Control inputs in addition to the explicit arguments. The link is at
entry RSP. Only AL is relevant for variadic calls. -/
def Plan.controlRanges (p : Plan) (entrySP : Nat) : List Range :=
  [⟨0, 8, .register (.gp .rsp)⟩, ⟨0, 8, .memory entrySP⟩] ++
    (if p.variadic then [⟨0, 1, .register (.gp .rax)⟩] else []) ++
    (match p.result with | .indirect .. => [⟨0, 8, .register (.gp .rdi)⟩] | _ => [])

def Plan.resultRanges (p : Plan) (storage : Option Nat) : Except String (List Range) :=
  match p.result, storage with
  | .void, none => .ok []
  | .direct cs, none => .ok (cs.map Range.ofChunk)
  | .indirect size _, some addr => .ok [⟨0, size, .memory addr⟩]
  | _, _ => .error "result storage does not match return convention"

def Plan.echoRanges (p : Plan) : List Range :=
  match p.result with | .indirect .. => [⟨0, 8, .register (.gp .rax)⟩] | _ => []

/-- Query the concrete value bits and their locations together. -/
def valueRanges : (ts : List Ty) → Values ts → List Allocation →
    Except String (List (List (Range × Pattern)))
  | [], _, [] => .ok []
  | t :: ts, (v, vs), a :: rest => do
      let rs ← a.ranges
      let p := t.shape.encode v
      return rs.map (fun r => (r, r.pattern p)) :: (← valueRanges ts vs rest)
  | _, _, _ => .error "argument count mismatch"

def Arguments.ranges {s : Signature} (args : Arguments s) (base : Nat := 0) :
    Except String (List (List (Range × Pattern))) := do
  let p ← s.plan base
  return (← valueRanges s.named args.named p.named) ++
    (← valueRanges s.mode.extras args.extras p.extras)

def resultPattern : (result : Option Ty) → ResultType result → Pattern
  | none, _ => ⟨0, 0⟩
  | some t, v => t.shape.encode v

def ReturnValue.ranges {s : Signature} (v : ReturnValue s) (storage : Option Nat := none) :
    Except String (List (Range × Pattern)) := do
  let p ← s.plan
  let rs ← p.resultRanges storage
  let image := resultPattern s.result v.value
  return rs.map (fun r => (r, r.pattern image))

end Silmaril.X86.ABI.SysV
