module

public import Silmaril.SSA.SSAParameters.Strengthen.Thms
public import Silmaril.SSA.SSAParameters.Invariant.Thms
public import Silmaril.SSA.SSAParameters.Dispatch.Thms

/-! A recursive invariant and counterexamples to local dead-code tests. -/

@[expose] public section

namespace SSA.Parameters.Examples

/-- An arbitrary impure test on unit. There are no equations for the test. -/
def sig : Sig where
  Base := Empty
  POp := Empty
  EOp := Unit
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc _ := .unit
  etrg _ := .sum .unit .unit

abbrev bit : sig.Ty := .sum .unit .unit
abbrev wide : Ctx sig := [bit, .unit]
abbrev narrow : Ctx sig := [.unit]

/-- The second block is syntactically reachable via the right tag of the loop parameter. -/
def loopBody : Rgn sig [bit] (wide ++ narrow) :=
  .case (.var (ε := .pure) .z)
    (.case (.eop () (.var .z)) (.br (.s (.s .z)) (.var .z)) (.br .z (.inl (.var .z))))
    (.br (.s .z) (.var .z))

def original (dead : Rgn sig [.unit] (wide ++ narrow)) : Blocks sig [] narrow wide
  | _, .z => loopBody
  | _, .s .z => dead

def optimized : Blocks sig [] narrow narrow :=
  Rgn.Blocks.one (.case (.eop () (.var .z)) (.br (.s .z) (.var .z)) (.br .z (.var .z)))

def leftTag : Encoding sig [] narrow wide
  | _, .z => ⟨bit, .z, .inl (.var .z)⟩

/-- A nested block uses the outer parameter even though its enclosing jump does not. -/
def capture : Rgn sig [bit] [bit] :=
  .wh [.unit] (.br .z .unit) (Rgn.Blocks.one (.br (.s .z) (.var (.s .z))))

def unused : Blocks sig [] [bit] [bit] :=
  Rgn.Blocks.one (.let_ (.eop () .unit) (.br (.s .z) (.var .z)))

/-- The effectful test result is wrapped in a known left tag. -/
def known : Rgn sig [] [.unit, bit] :=
  .case (.inl (B := .unit) (.eop () .unit)) (.br (.s .z) (.var .z)) (.br .z .unit)

def emptyBlocks : Rgn.LSubst sig [] [] [.unit, bit] := fun _ x => nomatch x

/-- Two continuations with different capture types and the same argument type. -/
def targets : Table sig [.prod .unit bit, .prod bit bit] bit 2 where
  env := Fin.cases .unit (fun _ => bit)
  target := Fin.cases .z (fun _ => .s .z)

/-- The first and third blocks drop their payloads. The second still consumes its own. -/
def mixed : Blocks sig [] [bit] [bit, bit, .zero]
  | _, .z => .br (.s .z) (.inr .unit)
  | _, .s .z => .br (.s (.s (.s .z))) (.var .z)
  | _, .s (.s .z) => .br .z (.inl .unit)

end SSA.Parameters.Examples
