module

public import Silmaril.SSA.AssertionPowerset.Completeness.Thms
public import Silmaril.SSA.AssertionPowerset.Instructions.Thms

/-! # Krishnaswami's four fixed heap operations as a λ_lab signature -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.HeapTheory

open _root_.SSA CategoryTheory

/-- Arbitrary data and pure instructions with distinguished location and value types. -/
structure Data where
  Base : Type
  loc : Base
  val : Base
  base : Base → Type
  POp : Type
  src : POp → Ty Base
  trg : POp → Ty Base
  pop (p : POp) : (src p).interp base ⟶ (trg p).interp base

/-- Exactly the ordinary instructions of §1.1. -/
inductive Kind
  | read | write | alloc | free
  deriving DecidableEq

variable (D : Data)

abbrev Data.Loc := D.base D.loc
abbrev Data.Val := D.base D.val
abbrev Data.State := Heap D.Loc D.Val

abbrev Data.sig : Sig where
  Base := D.Base
  POp := D.POp
  psrc := D.src
  ptrg := D.trg
  EOp := Kind
  esrc
    | .read | .free => .base D.loc
    | .write => .prod (.base D.loc) (.base D.val)
    | .alloc => .base D.val
  etrg
    | .read => .base D.val
    | .alloc => .base D.loc
    | .write | .free => .unit

variable [DecidableEq D.Loc]

/-- Ghost values are needed only by reads. -/
def readContract (l : D.Loc) : Contract D.State D.Val where
  Ghost := D.Val
  pre e := (Heap.Op.read l e).pre
  post e := (Heap.Op.read l e).post

def contract {X : Type} (f : Heap.Op D.Loc D.Val X) : Contract D.State X where
  Ghost := Unit
  pre _ := f.pre
  post _ := f.post

@[reducible] noncomputable def Data.spec : Spec D.State D.sig where
  impl.base := D.base
  impl.pop := D.pop
  impl.eop
    | .read => Heap.read
    | .write => fun p => Heap.write p.1 p.2
    | .alloc => Heap.alloc
    | .free => Heap.free
  contract
    | .read => readContract D
    | .write => fun p => contract D (.write p.1 p.2)
    | .alloc => fun v => contract D (.alloc v)
    | .free => fun l => contract D (.free l)

end Silmaril.SSA.AssertionPowerset.HeapTheory
