module

public import Silmaril.Wasm.Execution.ForthEngine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Defs
public import Silmaril.Calculi.Forth.Concrete.Defs
public import Std.Data.HashMap.Basic

/-! # Batch reader for structured Forth with a resident dictionary -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source

open Silmaril.Calculi.Forth

/-- An ordinary word may change the data stack but cannot transfer control. -/
def straight : Op → Bool
  | .halt | .jump | .jz | .call | .ret => false
  | _ => true

structure Action where
  op : Op
  imm : Cell := 0
  valid : straight op = true := by decide
  deriving Repr, DecidableEq

/-- Calls refer to definition ordinals. Loops and branches contain syntax,
never target instruction addresses. -/
inductive Block
  | empty
  | act (a : Action)
  | call (id : Nat)
  | exit
  | seq (first second : Block)
  | branch (yes no : Block)
  | until (body : Block)
  | again (body : Block)
  | whileDo (test body : Block)
  deriving Repr, DecidableEq

structure Program where
  main : Block
  defs : List (String × Block)
  deriving Repr, DecidableEq

/-- Ordinal zero is the anonymous top level. Definitions follow in source order. -/
def Program.blocks (p : Program) : List (String × Block) := ("", p.main) :: p.defs

def Block.literal (x : Int) : Block := .act { op := .lit, imm := BitVec.ofInt 32 x }

/-- The composite stack and test forms expand before execution. -/
def ofConcrete : Concrete.Prim → Block
  | .add => .act { op := .add }
  | .sub => .act { op := .sub }
  | .mul => .act { op := .mul }
  | .div => .act { op := .div }
  | .eq => .act { op := .eq }
  | .lt => .act { op := .lt }
  | .zeroEq => .seq (.literal 0) (.act { op := .eq })
  | .stack .dup => .act { op := .dup }
  | .stack .drop => .act { op := .drop }
  | .stack .swap => .act { op := .swap }
  | .stack .over => .act { op := .over }
  | .stack .rot => .act { op := .rot }
  | .stack .nip => .seq (.act { op := .swap }) (.act { op := .drop })
  | .stack .tuck => .seq (.act { op := .swap }) (.act { op := .over })
  | .stack .twoDup => .seq (.act { op := .over }) (.act { op := .over })
  | .stack .twoDrop => .seq (.act { op := .drop }) (.act { op := .drop })

def primitive? : String → Option Block
  | "mod" => some (.act { op := .mod })
  | "and" => some (.act { op := .and })
  | "or" => some (.act { op := .or })
  | "xor" => some (.act { op := .xor })
  | s => (Concrete.primitive? s).map ofConcrete

inductive Error
  | words (reason : Words.Error)
  | syntax (reason : Concrete.ParseError)
  | badCall (id : Nat)
  | codeSize (required limit : Nat)
  deriving Repr, DecidableEq

def reserved : List String :=
  [":", ";", "if", "else", "then", "recurse", "exit",
    "begin", "again", "until", "while", "repeat", "(", ")", "\\"]

/-- Parenthesis comments can cross lines. A standalone backslash skips
the rest of its line outside a parenthesis comment. -/
def tokenize (text : String) : Except Concrete.ParseError (List String) := do
  let mut tokens := []
  let mut comment := false
  for line in text.toLower.splitToList (· == '\n') do
    for t in line.splitToList Char.isWhitespace do
      if comment then
        if t == ")" then comment := false
      else if t == "(" then comment := true
      else if t == ")" then throw (.unexpected t)
      else if t == "\\" then break
      else if !t.isEmpty then tokens := t :: tokens
  if comment then throw (.missingEnd ")")
  return tokens.reverse

namespace Reader

/-- Adjacent fragments of equal rank are paired. A long straight-line
body thus has logarithmic sequence depth. The newest fragment comes first. -/
abbrev Parts := List (Nat × Block)

def push (b : Block) (rank : Nat) : Parts → Parts
  | [] => [(rank, b)]
  | (n, a) :: rest =>
    if n == rank then push (.seq a b) (rank + 1) rest
    else (rank, b) :: (n, a) :: rest

def finish : Parts → Block
  | [] => .empty
  | (_, b) :: bs => bs.foldl (fun acc (_, a) => .seq a acc) b

inductive Frame
  | if_ (saved : Parts) (yes : Option Block)
  | begin_ (saved : Parts)
  | while_ (saved : Parts) (test : Block)

def Frame.closer : Frame → String
  | .if_ .. => "then"
  | .begin_ .. => "until, again or while"
  | .while_ .. => "repeat"

structure State where
  base : Nat := 0
  names : Std.HashMap String Block := {}
  defs : Array (String × Block) := #[]
  current : Option (String × Parts) := none
  frames : List Frame := []
  parts : Parts := []

def State.emit (s : State) (b : Block) : State := { s with parts := push b 0 s.parts }

def State.resolve (s : State) (t : String) : Except Concrete.ParseError Block := do
  if let some b := s.names[t]? then return b
  if let some b := primitive? t then return b
  if let some n := t.toInt? then return .literal n
  throw (.unknown t)

/-- Reserve the next ordinal when opening a definition but bind its name
only on completion. RECURSE addresses the current definition directly. -/
def State.token (s : State) (t : String) : Except Concrete.ParseError State := do
  match t with
  | ";" =>
    let some (name, saved) := s.current | throw (.unexpected t)
    if let f :: _ := s.frames then throw (.missingEnd f.closer)
    return { s with current := none, parts := saved,
                    names := s.names.insert name (.call (s.base + s.defs.size + 1)),
                    defs := s.defs.push (name, finish s.parts) }
  | "recurse" | "exit" =>
    unless s.current.isSome do throw (.unexpected t)
    return s.emit (if t == "exit" then .exit else .call (s.base + s.defs.size + 1))
  | "if" => return { s with frames := .if_ s.parts none :: s.frames, parts := [] }
  | "else" =>
    let .if_ saved none :: fs := s.frames | throw (.unexpected t)
    return { s with frames := .if_ saved (some (finish s.parts)) :: fs, parts := [] }
  | "then" =>
    let .if_ saved yes :: fs := s.frames | throw (.unexpected t)
    let last := finish s.parts
    let b := match yes with
      | none => Block.branch last .empty
      | some first => .branch first last
    return { s with frames := fs, parts := push b 0 saved }
  | "begin" => return { s with frames := .begin_ s.parts :: s.frames, parts := [] }
  | "until" | "again" =>
    let .begin_ saved :: fs := s.frames | throw (.unexpected t)
    let b := finish s.parts
    return { s with frames := fs, parts := push (if t == "until" then .until b else .again b) 0 saved }
  | "while" =>
    let .begin_ saved :: fs := s.frames | throw (.unexpected t)
    return { s with frames := .while_ saved (finish s.parts) :: fs, parts := [] }
  | "repeat" =>
    let .while_ saved test :: fs := s.frames | throw (.unexpected t)
    return { s with frames := fs, parts := push (.whileDo test (finish s.parts)) 0 saved }
  | _ => return s.emit (← s.resolve t)

def read (s : State) : List String → Except Concrete.ParseError Program
  | [] =>
    match s.frames with
    | f :: _ => .error (.missingEnd f.closer)
    | [] => if s.current.isSome then .error (.missingEnd ";")
            else .ok ⟨finish s.parts, s.defs.toList⟩
  | [":"] => .error .missingName
  | ":" :: name :: ts =>
    if s.current.isSome || !s.frames.isEmpty then .error (.unexpected ":")
    else if reserved.contains name || name.toInt?.isSome then .error (.invalidName name)
    else read { s with current := some (name, s.parts), parts := [] } ts
  | t :: ts => do read (← s.token t) ts

end Reader

/-- User definitions shadow imported words, which shadow core primitives.
Syntax and integer tokens cannot be rebound. Word slots follow import order. -/
def readAfter (previous : List String) (ws : Words.Table) (text : String) : Except Error Program := do
  (Words.check ws reserved).mapError Error.words
  let mut names : Std.HashMap String Block := {}
  for (d, i) in ws.zipIdx do
    if d.key.toInt?.isSome then throw (.words .invalidName)
    names := names.insert d.key (.act { op := .builtin, imm := BitVec.ofNat 32 i })
  for (key, i) in previous.zipIdx do
    unless key.isEmpty do names := names.insert key (.call i)
  let tokens ← (tokenize text).mapError Error.syntax
  (Reader.read { base := previous.length, names } tokens).mapError Error.syntax

def parse (ws : Words.Table) (text : String) : Except Error Program :=
  readAfter [] ws text

end Silmaril.Wasm.Execution.ForthEngine.Source
