module

public import Silmaril.Dwarf.Location.Pieces.Model.Defs

/-! # Splitting a location expression only at decoded composition operations -/

@[expose] public section

namespace Silmaril.Dwarf.Location.Pieces

open Wire (Cursor)
open Control (Error)

inductive Mark where
  | plain | extended | value
  | cast (dst : Ty) (reinterpret : Bool)
  | load (base : IntegerType)

/-- Classify whole instructions, including their operands. Composition
bytes inside a counted implicit value or a displacement are ordinary data. -/
def readMark (ctx : Context) : DecodeM (Sum Mark (Nat × Nat)) := do
  let start ← get
  let code ← fixed 1
  set start
  if [0x19, 0x1b, 0x1d, 0x1f, 0x20, 0x26, 0x28, 0x2f].contains code then
    let _ ← Control.readAction ctx
    return .inl .extended
  match ← readOp ctx with
  | .piece n off => return .inr (n, off)
  | .pick _ | .drop => return .inl .extended
  | .castTo dst re => return .inl (.cast dst re)
  | .typedDeref b => return .inl (.load b)
  | .stackValue => return .inl .value
  | _ => return .inl .plain

structure Run where
  marks : List (Nat × Mark)
  stop : Cursor
  delimiter : Option (Nat × Nat)
  next : Cursor

/-- A run ends precisely at the first composition instruction or at EOF. -/
inductive Splits (ctx : Context) : Cursor → Run → Prop
  | done {c} (eof : c.remaining = 0) : Splits ctx c ⟨[], c, none, c⟩
  | piece {c dims r} (read : readMark ctx c = .ok (.inr dims, r)) :
      Splits ctx c ⟨[], c, some dims, r⟩
  | next {c mark r tail} (read : readMark ctx c = .ok (.inl mark, r))
      (rest : Splits ctx r tail) :
      Splits ctx c { tail with marks := (c.pos, mark) :: tail.marks }

def splitRun (ctx : Context) : Nat → Cursor → Except Error Run
  | 0, _ => .error (.decode .tooLong)
  | n + 1, c =>
    if c.remaining = 0 then .ok ⟨[], c, none, c⟩
    else do
      let (kind, r) ← (readMark ctx c).mapError .decode
      match kind with
      | .inr dims => return ⟨[], c, some dims, r⟩
      | .inl mark =>
        let tail ← splitRun ctx n r
        return { tail with marks := (c.pos, mark) :: tail.marks }

/-- Extended operations require eager execution. A terminal typed cast
or typed load may follow the checked generic program. -/
def Run.extended (r : Run) : Bool :=
  r.marks.any fun (_, k) => match k with | .extended => true | _ => false

/-- Walk backwards from stack_value through consecutive casts. The first
typed load, if any, consumes the word as an address. -/
def suffixAt (endPos : Nat) : List (Nat × Mark) → Nat × Suffix
  | (pos, .cast dst re) :: ms =>
    let (start, arg) := suffixAt pos ms
    (start, .cast arg dst re)
  | (pos, .load b) :: _ => (pos, .load b)
  | _ => (endPos, .word)

def Run.cut (r : Run) : Nat × Option Suffix :=
  match r.marks.reverse with
  | (pos, .value) :: ms =>
    match suffixAt pos ms with
    | (_, .word) => (r.stop.pos, none)
    | (start, s) => (start, some s)
  | _ => (r.stop.pos, none)

def subblock (c : Cursor) (stop : Nat) : Except Error Cursor :=
  if stop < c.pos then .error .badProgram
  else do
    let (b, _) ← (Wire.take (stop - c.pos) c).mapError (fun err => .decode (.wire err))
    return b

def compatible (p : Control.Checked) : Option Suffix → Bool
  | none => true
  | some s => !p.val.code.any (fun i => i.op.terminal) && s.valid p.val.size

def compile (ctx : Context) (c : Cursor) (r : Run) : Except Error Source :=
  if r.extended then do
    let cut := r.cut
    let b ← subblock c cut.1
    let p ← Control.readProgram ctx b
    if compatible p cut.2 then return .program p cut.2
    else throw (.decode .badDescription)
  else do
    let b ← subblock c r.stop.pos
    match ← (readDescription ctx b).mapError .decode with
    | .whole s => return .direct s
    | .composite _ => throw (.decode .badDescription)

def SliceOf (c : Cursor) (endPos : Nat) (b : Cursor) : Prop :=
  b.data = c.data ∧ b.pos = c.pos ∧ b.limit = endPos ∧ endPos ≤ c.limit

/-- Each bounded program tiles only its own subblock. All its relative
edges stay inside it or reach its end, even on unreachable paths. -/
def Compiled (ctx : Context) (c : Cursor) (r : Run) : Source → Prop
  | .direct s => ∃ b, SliceOf c r.stop.pos b ∧ readDescription ctx b = .ok (.whole s)
  | .program p suffix =>
    suffix = r.cut.2 ∧ compatible p suffix = true ∧ p.val.size = ctx.size ∧
      ∃ b, SliceOf c r.cut.1 b ∧ p.val.stop = b.remaining ∧
        Control.Disassembles ctx b.pos b p.val.code

inductive Composite (ctx : Context) : Cursor → List Fragment → Prop
  | done {c} (eof : c.remaining = 0) : Composite ctx c []
  | next {c r src n off fs} (run : Splits ctx c r) (piece : r.delimiter = some (n, off))
      (width : 0 < n ∧ n ≤ maxBits) (expr : Compiled ctx c r src)
      (tail : Composite ctx r.next fs) : Composite ctx c (⟨src, n, off⟩ :: fs)

def Parsed (ctx : Context) (c : Cursor) (l : Local) : Prop :=
  c.remaining ≤ 1024 ∧ l.size = ctx.size ∧ match l.body with
  | .inl src => ∃ r, Splits ctx c r ∧ r.delimiter = none ∧ Compiled ctx c r src
  | .inr fs => fs ≠ [] ∧ (fs.map Fragment.bits).sum ≤ maxBits ∧ Composite ctx c fs

def readFragments (ctx : Context) : Nat → Cursor → Run → Except Error (List Fragment)
  | 0, _, _ => .error (.decode .tooLong)
  | n + 1, c, r =>
    match r.delimiter with
    | none => .error (.decode .badDescription)
    | some (bits, off) =>
      if 0 < bits ∧ bits ≤ maxBits then do
        let src ← compile ctx c r
        let tail ← if r.next.remaining = 0 then pure []
          else do readFragments ctx n r.next (← splitRun ctx (r.next.remaining + 1) r.next)
        return ⟨src, bits, off⟩ :: tail
      else .error (.decode .badWidth)

/-- Parse a reusable local before taking any machine observations. -/
def readLocal (ctx : Context) (c : Cursor) : Except Error Local :=
  if c.remaining > 1024 then .error (.decode .tooLong)
  else do
    let r ← splitRun ctx (c.remaining + 1) c
    match r.delimiter with
    | none => return ⟨ctx.size, .inl (← compile ctx c r)⟩
    | some _ =>
      let fs ← readFragments ctx c.remaining c r
      if (fs.map Fragment.bits).sum ≤ maxBits then return ⟨ctx.size, .inr fs⟩
      else throw (.decode .badWidth)

def decode (ctx : Context) (bytes : List UInt8) : Except Error Local :=
  readLocal ctx (Cursor.ofBytes ⟨bytes.toArray⟩)

end Silmaril.Dwarf.Location.Pieces
