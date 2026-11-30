module

public import Silmaril.Computability.BusyBeaver.ZFC549.Checker.Defs
public import Mathlib.Logic.Relation

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC549.Outer

open Checker

/-- The two enumeration registers immediately before `decz prooflist`. -/
structure Cursor where
  prooflist : Nat
  nextproof : Nat
  deriving DecidableEq, Repr

namespace Cursor

/-- A zero continuation loads the next candidate. A positive continuation is decremented. -/
def load (c : Cursor) : Nat × Nat :=
  if c.prooflist = 0 then (c.nextproof, c.nextproof + 1) else
    (c.prooflist - 1, c.nextproof)

/-- Decode the four command fields of the loaded payload. -/
def command (c : Cursor) : Command := (decode c.load.1).1

/-- Project an iteration that continued onto the enumeration registers. The
body's return test is outside this projection. -/
def advance (c : Cursor) : Cursor :=
  ⟨(decode c.load.1).2, c.load.2⟩

/-- Finite scheduling history with the body return test erased. -/
def Reaches (start finish : Cursor) : Prop :=
  Relation.ReflTransGen (fun (a b : Cursor) => a.advance = b) start finish

end Cursor

/-- A lifted finite history in which the supplied body completed every step.
The body maps `none` to returning from `main`. -/
def LiveReaches (body : Command → Stack → Option Stack) (start finish : Cursor × Stack) : Prop :=
  Relation.ReflTransGen (fun (a b : Cursor × Stack) =>
    a.1.advance = b.1 ∧ body a.1.command a.2 = some b.2) start finish

/-- The opcode-17 payload identified by the final-clause analysis. -/
def witnessPayload : Nat := pack ⟨17, 1, 0, 12⟩ 0

/-- B1 with all three parameters zero, selected by the all-zero command. -/
def b1Zero : Nat :=
  let p := Formula.imp (.eq 0 0) (.eq 0 0)
  (Formula.imp p (.imp p p)).encode

/-- The source stack just before the last opcode-16 command preceding the
witness. The suffix starts at the final B1 of candidate `witnessPayload - 4`.
The following opcode 14 pushes its selected formula under the source frame.
GEN with variable 3 then replaces that formula by its universal closure
and a second B1 pushes above it. The value emitted by opcode 14 is arbitrary
here because its encoding is immaterial to the suffix invariant. -/
def predecessorStack (incoming : Stack) (slot14 : Nat) : Stack :=
  let beforeGen := (incoming.push b1Zero).push slot14
  let afterGen : Stack := ⟨pair 4 (pair beforeGen.top 3), beforeGen.tail⟩
  afterGen.push b1Zero

/-- The successful branch's result under the pinned emitter's additive
register assignment. This is a local arithmetic model, before any tape
simulation. -/
def additiveResult (minor major conclusion : Nat) : Nat :=
  let assembled := pair 2 (pair conclusion minor)
  if assembled = major then assembled + conclusion else 0

end Silmaril.Computability.BusyBeaver.ZFC549.Outer
