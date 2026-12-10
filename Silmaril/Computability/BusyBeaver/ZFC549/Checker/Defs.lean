module

public import Silmaril.Logic.SetTheory.Inductive.Named

@[expose] public section

/-!
The final detachment clause of the pinned Wade source, at the level of natural
number registers. See `docs/projects/computability/zfc-proof-search-fixture.md` for the source
ranges and the distinction between source execution and the binary table.
-/

namespace Silmaril.Computability.BusyBeaver.ZFC549.Checker

/-- The diagonal base in the source's Cantor numbering. -/
def triangular (n : Nat) : Nat := n * (n + 1) / 2

/-- The first coordinate, rather than the second, is the offset along a diagonal. -/
def pair (a b : Nat) : Nat := a + triangular (a + b)

/-- Invert the Cantor numbering using integer square root. -/
def unpair (n : Nat) : Nat × Nat :=
  let diagonal := (Nat.sqrt (8 * n + 1) - 1) / 2
  let a := n - triangular diagonal
  (a, diagonal - a)

/-- The primitive formula constructors emitted by the executable stack helpers. -/
inductive Formula
  | eq (left right : Nat)
  | mem (left right : Nat)
  | imp (antecedent consequent : Formula)
  | neg (body : Formula)
  | all (name : Nat) (body : Formula)

namespace Formula

/-- The executable helpers put the tag first and binary operands in stack order. -/
def encode : Formula → Nat
  | .eq x y => pair 0 (pair y x)
  | .mem x y => pair 1 (pair y x)
  | .imp p q => pair 2 (pair q.encode p.encode)
  | .neg p => pair 3 p.encode
  | .all x p => pair 4 (pair p.encode x)

/-- Read the same formula in Silmaril's membership language. -/
def toNamed : Formula → Logic.SetTheory.Inductive.Named.Formula Nat
  | .eq x y => .eq x y
  | .mem x y => .mem x y
  | .imp p q => .imp p.toNamed q.toNamed
  | .neg p => .neg p.toNamed
  | .all x p => .all x p.toNamed

/-- Interpret variable names in a scoped Silmaril context. -/
def lower {n : Nat} (ρ : Nat → Fin n) (p : Formula) :
    Logic.SetTheory.Inductive.Formula n :=
  p.toNamed.lower ρ

end Formula

/-- A proof stack as the source's two natural-number registers. -/
structure Stack where
  top : Nat
  tail : Nat
  deriving DecidableEq, Repr

namespace Stack

/-- Save the old top below the given code. -/
def push (stack : Stack) (code : Nat) : Stack :=
  ⟨code, pair stack.top stack.tail⟩

/-- The executable `cons` helper pairs the top with the element immediately below it. -/
def cons (stack : Stack) : Stack :=
  let (old, rest) := unpair stack.tail
  ⟨pair stack.top old, rest⟩

/-- The executable `wim` helper invokes `cons`, pushes tag 2, and invokes `cons` again. -/
def wim (stack : Stack) : Stack :=
  (stack.cons.push 2).cons

/-- Abstract the final `select` stack action with the counter as read before `decz`. -/
def select (counter : Nat) (stack : Stack) : Stack :=
  let (saved, rest) := unpair stack.tail
  ⟨if counter = 0 then saved else stack.top, rest⟩

end Stack

/-- The four consecutive values read by the source's `main` loop. -/
structure Command where
  opcode : Nat
  param1 : Nat
  param2 : Nat
  param3 : Nat
  deriving DecidableEq, Repr

/-- Decode one command and the packed continuation register. -/
def decode (code : Nat) : Command × Nat :=
  let (opcode, rest) := unpair code
  let (p1, rest) := unpair rest
  let (p2, rest) := unpair rest
  let (p3, rest) := unpair rest
  (⟨opcode, p1, p2, p3⟩, rest)

/-- Encode one command with the desired raw continuation register. -/
def pack (cmd : Command) (rest : Nat) : Nat :=
  pair cmd.opcode (pair cmd.param1 (pair cmd.param2 (pair cmd.param3 rest)))

/-- The earlier B6a block mutates both arguments with this unconditional helper. -/
def safety (value avoid : Nat) : Nat :=
  if value = avoid then value + 1 else value

/-- The numeric equality in the last DET block, in the source helper's operand order. -/
def detachmentMatches (minor major conclusion : Nat) : Bool :=
  pair 2 (pair conclusion minor) == major

/-- The literal final clause in natural-number register semantics. The provisional top
can be any value left by preceding selectors. At counter 1 the two `cparam` calls
consume operands below that top. At higher counters the operands come from the command.
The parameter values supplied here are those after B6a's safety calls. -/
def finalClause (counter conclusion minor major : Nat) (stack : Stack) : Stack :=
  let (minor, major, tail) :=
    if counter = 1 then
      let (p, tail) := unpair stack.tail
      let (q, rest) := unpair tail
      (p, q, rest)
    else (minor, major, stack.tail)
  let assembled := ((Stack.mk stack.top tail).push minor |>.push conclusion).wim
  let result := if assembled.top == major then conclusion else 0
  Stack.select counter { assembled with top := result }

/-- Execute just the final-clause slice for a command. B1 has saved the previous top
below the provisional top. The first fifteen selectors have consumed fifteen
units from an opcode of at least sixteen. -/
def step (cmd : Command) (stack : Stack) : Option Stack :=
  if cmd.opcode < 16 then none else
    some (finalClause (cmd.opcode - 15) (safety cmd.param1 cmd.param3)
      (safety cmd.param2 cmd.param3) cmd.param3 ⟨0, pair stack.top stack.tail⟩)

/-- Outcomes of a bounded check of the final-clause fragment. -/
inductive CandidateResult
  | hit (stack : Stack)
  | exhausted (stack : Stack)
  | unsupported (opcode : Nat)
  | outOfFuel
  deriving DecidableEq, Repr

/-- Advance within one candidate. A nonzero continuation is decremented by the next
`decz prooflist`. Zero ends this candidate and lets the outer search reset the register. -/
def checkWithin : Nat → Nat → Stack → CandidateResult
  | 0, _, _ => .outOfFuel
  | fuel + 1, code, stack =>
    let (cmd, rest) := decode code
    match step cmd stack with
    | none => .unsupported cmd.opcode
    | some next =>
      if next.top = 1 then .hit next
      else if rest = 0 then .exhausted next
      else checkWithin fuel (rest - 1) next

/-- Check a numeric candidate in the covered slice, keeping its incoming stack. -/
def checkCandidate (code : Nat) (stack : Stack) : CandidateResult :=
  checkWithin (code + 1) code stack

/-- A finite source-level trace that reaches the code-1 test in the covered slice.
The indices are the current candidate payload, incoming stack and stack at the hit. -/
inductive CandidateHits : Nat → Stack → Stack → Prop
  | finish {code : Nat} {stack next : Stack}
      (stepEq : step (decode code).1 stack = some next) (hit : next.top = 1) :
      CandidateHits code stack next
  | advance {code : Nat} {stack next last : Stack}
      (stepEq : step (decode code).1 stack = some next) (miss : next.top ≠ 1)
      (cont : (decode code).2 ≠ 0)
      (later : CandidateHits ((decode code).2 - 1) next last) :
      CandidateHits code stack last

end Silmaril.Computability.BusyBeaver.ZFC549.Checker
