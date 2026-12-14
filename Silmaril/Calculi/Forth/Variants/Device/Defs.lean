module

public import Silmaril.Calculi.Forth.Variants.Indexed.Defs

/-! # Integer Forth with a bounded heap and buffered byte streams -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants.Device

inductive Op where
  | core (p : Concrete.Prim)
  | fetch | store | key | emit
  deriving Repr, DecidableEq

/-- The client supplies the heap and input. Output is in chronological order. -/
structure World where
  heap : Array Int := #[]
  input : List UInt8 := []
  output : Array UInt8 := #[]
  deriving Repr, DecidableEq

abbrev Store := Effects.Store Int World

/-- The stack head is the address for both memory operations. Each rejected
operation preserves its input store, including the offending operands. -/
def handler : Effects.Handler Int Op World
  | .core op, st =>
    match op.apply st.stack with
    | .ok s => .ok ⟨s, st.world⟩
    | .error e => .error e st
  | .fetch, st@⟨addr :: s, w⟩ =>
    if addr < 0 then .error .invalidOperand st
    else match w.heap[addr.toNat]? with
      | none => .error .invalidOperand st
      | some a => .ok ⟨a :: s, w⟩
  | .store, st@⟨addr :: a :: s, w⟩ =>
    if addr < 0 then .error .invalidOperand st
    else if h : addr.toNat < w.heap.size then
      .ok ⟨s, { w with heap := w.heap.set addr.toNat a h }⟩
    else .error .invalidOperand st
  | .key, st =>
    match st.world.input with
    | [] => .error .invalidOperand st
    | b :: bs => .ok ⟨Int.ofNat b.toNat :: st.stack, { st.world with input := bs }⟩
  | .emit, st@⟨a :: s, w⟩ =>
    if 0 ≤ a ∧ a < 256 then .ok ⟨s, { w with output := w.output.push a.toNat.toUInt8 }⟩
    else .error .invalidOperand st
  | _, st => .error .underflow st

def rules (p : Program Int Op) : Effects.Rules Int Nat Op := ⟨p.dict, (· != 0)⟩

def lift (p : Concrete.Program) : Program Int Op := (Program.ofConcrete p).map id .core

abbrev Vocabulary := List (String × Op)

def standard : Vocabulary := [("@", .fetch), ("!", .store), ("key", .key), ("emit", .emit)]

/-- Prebind names at addresses below the compiler's first fresh address.
Each native definition is a one-primitive body. Its call and return cost
ordinary steps. User definitions can shadow these names. -/
def parseWith (vocab : Vocabulary) (source : String) :
    Except Concrete.ParseError (Program Int Op) := do
  let names := vocab.mapIdx fun i (name, _) => (name.toLower, i)
  let tokens := (source.toLower.splitToList Char.isWhitespace).filter (· != "")
  let p ← Concrete.Compiler.compile { next := vocab.length, names } tokens
  let q := lift p
  let builtins := vocab.mapIdx fun i (_, op) => (i, [Word.prim op])
  return { q with entries := q.entries ++ builtins }

def parse (source : String) := parseWith standard source

def run (p : Program Int Op) (n : Nat) (st : Store) : Effects.Result Int Nat Op World :=
  Effects.run (rules p) handler n (.start p.main st.stack st.world)

def runIndexed (p : Program Int Op) (n : Nat) (st : Store) : Indexed.Result Int Nat Op World :=
  (Indexed.compile p).run (rules p).test handler n st

/-- Parse errors precede all execution. Suspension retains code, frames and store. -/
def interpret (source : String) (n : Nat) (st : Store := ⟨[], {}⟩) :
    Except Concrete.ParseError (Effects.Result Int Nat Op World) :=
  (parse source).map fun p => run p n st

end Silmaril.Calculi.Forth.Variants.Device
