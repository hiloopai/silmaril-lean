module

public import Silmaril.SSA.SSAClosurePaths.Thms
public import Silmaril.SSA.SSAClosure.Examples.Thms

/-! # Silent, effectful and blocked executions of a one-site loop -/

@[expose] public section

namespace SSA.Closure.Paths.Examples

def schema : Schema where
  Ground := Empty
  Kind := Unit
  arg _ := .unit
  sites := [((), [])]
  POp := Empty
  EOp := Bool
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc _ := .unit
  etrg _ := .unit

/-- The second operation has no successful response when disabled. -/
def runtime (enabled : Bool) : Runtime schema where
  ground := Empty.elim
  pureOp p := p.elim
  effectOp f _ := {_y | f = false ∨ enabled = true}

def again {Γ : Ctx schema.sig} : Body schema .unit Γ :=
  .label .here Closure.Examples.closed (.call (k := ()) (.var .z) .unit)

def spin (effects : Bool) : Program schema [] .unit where
  main := again
  block
    | .here => if effects then .eop false .unit (.eop true .unit again) else again

def first (enabled : Bool) : Event (runtime enabled) := ⟨⟨false, ()⟩, (), .inl rfl⟩
def second : Event (runtime true) := ⟨⟨true, ()⟩, (), .inr rfl⟩

/-- The initial test and loop entry precede a recurring tag test, two
completed effects, the join, the result test and the backedge. -/
def period : Word (runtime true) := [none, some (first true), some second, none, none, none]
def ordered : Tape (runtime true) :=
  Stream'.appendStream' [none, none] (Stream'.cycle period (by simp [period]))

def beforeSecond (enabled : Bool) : Word (runtime enabled) :=
  [none, none, none, some (first enabled)]

end SSA.Closure.Paths.Examples
