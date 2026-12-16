module

public import Silmaril.SSA.AssertionPowerset.Limits.Thms

/-! # Typing an exchange with imprecise contracts (S7) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.OrderExample

open _root_.SSA SSA.SepAlg

abbrev State := Limits.State

abbrev sig : Sig where
  Base := Unit
  POp := Empty
  EOp := Bool
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc _ := .unit
  etrg _ := .base ()

abbrev block : sig.LTy := .arr (.prod (.base ()) (.base ()))

/-- Both instructions always return zero. The first spec allows any number,
the second allows zero or the successor of a ghost chosen *before* the call. -/
def permits (f : Bool) (e x : Nat) : Prop := f = false ∨ x = 0 ∨ x = e + 1

def contract (f : Bool) : Contract State Nat where
  Ghost := Nat
  pre _ := {emp}
  post e x := {h | h = emp ∧ permits f e x}

@[reducible] noncomputable def spec : Spec State sig where
  impl.base _ := Nat
  impl.pop p := p.elim
  impl.eop _ := fun _ => ret (0 : Nat)
  contract f _ := contract f

def fg : Reg sig [] block :=
  .op false .unit (.op true .unit (.app .stoup (.pair (.var (.s .z)) (.var .z))))

def gf : Reg sig [] block :=
  .op true .unit (.op false .unit (.app .stoup (.pair (.var .z) (.var (.s .z)))))

def pre : spec.Refine [] .reg := fun _ _ => star {emp} {emp}

def post : spec.Refine [] (.lab block) :=
  fun _ p => {h | h = emp ∧ (p.2 = 0 ∨ p.2 = p.1 + 1)}

end Silmaril.SSA.AssertionPowerset.OrderExample
