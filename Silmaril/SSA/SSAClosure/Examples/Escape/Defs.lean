module

public import Silmaril.SSA.SSAClosure.Examples.Defs
public import Silmaril.SSA.SSAClosure.Higher.Thms
public import Silmaril.SSA.SSAParameters.Examples.Higher.Thms
public import Silmaril.SSA.SSANesting.Finite.Typed.Thms

/-! # Typed CPS elaboration of `SSA.Parameters.Higher.Examples.escape false` -/

@[expose] public section

namespace SSA.Closure.Escape

open Parameters.Higher.Examples (Block escape)
open scoped SSA.Ord.NestingCheck

abbrev num : SortTy Unit Block := .base (.inl ())
abbrev result : SortTy Unit Block := .base (.inr .saved)
abbrev retAddr : SortTy Unit Block := .base (.inr .receiver)
abbrev input : SortTy Unit Block := .prod num retAddr

def schema : Schema where
  Ground := Unit
  Kind := Block
  sites := [(.maker, []), (.saved, [num]), (.receiver, [])]
  arg
    | .maker => input
    | .saved => num
    | .receiver => result
  POp := Unit
  EOp := Empty
  psrc _ := .unit
  ptrg _ := num
  esrc := Empty.elim
  etrg := Empty.elim

def machine : Runtime schema where
  ground _ := Nat
  pureOp _ _ := (0 : Nat)
  effectOp f := f.elim

abbrev maker : schema.Site .maker [] := .here
abbrev saved : schema.Site .saved [num] := .there .here
abbrev receiver : schema.Site .receiver [] := .there (.there .here)

def all : List (Option Block) := [none, some .maker, some .saved, some .receiver]

/-- The four source parameters and two variables introduced by CPS. -/
abbrev globals : Ctx schema.sig := [num, num, num, result, retAddr, input]

def bind : Option Block → Ord.Lab globals
  | none => ⟨num, .z⟩
  | some .maker => ⟨num, .s .z⟩
  | some .saved => ⟨num, .s (.s .z)⟩
  | some .receiver => ⟨result, .s (.s (.s .z))⟩

/-- In maker, after destructuring the CPS argument. -/
def now : List (Ord.Lab globals) :=
  [⟨retAddr, .s (.s (.s (.s .z)))⟩, bind (some .maker), ⟨input, .s (.s (.s (.s (.s .z))))⟩]

def make : Body schema num [input] :=
  letI : DecidableEq (Sigma (Var globals)) := Ord.NestingCheck.labelEq globals
  .letpair (.var .z) (Scope.literal (Scope.fields (escape false) all bind (some .saved)) now saved
    (by intro x hx; change x ∈ [bind (some .maker)] at hx; exact (List.mem_singleton.mp hx) ▸ .tail _ (.head _))
    (.call (k := .receiver) (.var (.s .z)) (.var .z)))

/-- Receiver is the return continuation of the maker application. It
applies the returned closure to zero. It never references the saved site. -/
def program : Program schema [num] num where
  main := .label maker Examples.closed
    (Body.apply (k := .maker) (A := num) rfl (.var .z) (.var (.s .z)) receiver Examples.closed)
  block
    | .here => make
    | .there .here => .ret (.var (.s .z))
    | .there (.there .here) => .pop () .unit (.call (k := .saved) (.var (.s .z)) (.var .z))

end SSA.Closure.Escape
