module

public import Silmaril.SSA.AssertionIdeas.Examples.Thms

/-! # Neel Krishnaswami's §5.10 program as an intrinsically typed λ_lab region -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Worked

open AssertionPowerset _root_.SSA CategoryTheory

inductive SortName
  | loc | value | arg | result

inductive Instr
  | store | load | invoke

abbrev sig : Sig where
  Base := SortName
  POp := Unit
  psrc _ := .base .value
  ptrg _ := .sum .unit .unit
  EOp := Instr
  esrc
    | .store => .prod (.base .loc) (.base .value)
    | .load => .base .loc
    | .invoke => .base .arg
  etrg
    | .store => .unit
    | .load => .base .value
    | .invoke => .base .result

abbrev ctx : Ctx sig := [.base .loc, .base .value, .base .arg]
abbrev exits : sig.LTy := .prod (.arr (.base .result)) (.arr (.base .result))

/-- The input variables are the location, the representation of zero
and the argument to the abstract call. -/
def original : Reg sig ctx exits :=
  .op .store (.pair (.var .z) (.var (.s .z)))
    (.op .invoke (.var (.s (.s (.s .z))))
      (.op .load (.var (.s (.s .z)))
        (.case (.pop () (.var .z))
          (.app (.fst .stoup) (.var (.s (.s .z))))
          (.app (.snd .stoup) (.var (.s (.s .z)))))))

def optimized : Reg sig ctx exits :=
  .op .store (.pair (.var .z) (.var (.s .z)))
    (.op .invoke (.var (.s (.s (.s .z)))) (.app (.fst .stoup) (.var .z)))

variable {L V X Y : Type} [DecidableEq L]

noncomputable def interp (isz : V → Bool) (f : X → Beh (Heap L V) Y) : Interp sig (model (Heap L V)) where
  base
    | .loc => L
    | .value => V
    | .arg => X
    | .result => Y
  pop _ := ↾(fun v => if isz v then Sum.inl () else Sum.inr ())
  eop
    | .store => fun p => Heap.write p.1 p.2
    | .load => Heap.read
    | .invoke => f

noncomputable def run (isz : V → Bool) (f : X → Beh (Heap L V) Y) (l : L) (zero : V) (v : X)
    (r : Reg sig ctx exits) : Beh (Heap L V) (Y ⊕ Y) :=
  (interp isz f).interpL r ((((), v), zero), l)

end Silmaril.SSA.AssertionIdeas.Worked
