module

public import Silmaril.SSA.PowersetComparison.Closure.Thms
public import Silmaril.SSA.AssertionPowerset.Ghost.Thms

/-! Neel Krishnaswami's powerset note §5.3. Realize relational simulations
using ordinary instructions of an extended signature. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison.Logical

open _root_.SSA SSA.SepAlg AssertionPowerset

/-- Add two operations explicitly. Neither changes the immutable inputs. -/
inductive Op
  | any | test

abbrev sig : Sig where
  Base := Bool
  POp := Empty
  EOp := Op
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc
    | .any => .unit
    | .test => .prod (.base false) (.base true)
  etrg
    | .any => .base true
    | .test => .unit

variable {H X Y : Type} [SepAlg H] (R : X → Y → Set H)

/-- The test inspects the whole resource. A successful test only certifies
possibility on the owned part. Its contract ghost can be an arbitrary predicate. -/
@[reducible] noncomputable def spec : Spec H sig where
  impl.base
    | false => X
    | true => Y
  impl.pop e := e.elim
  impl.eop
    | .any => fun _ => Ghost.choose Y
    | .test => fun p => Ghost.guard (R p.1 p.2) (ret ())
  contract
    | .any => fun _ => ⟨Unit, fun _ => {emp}, fun _ _ => {emp}⟩
    | .test => fun p => ⟨Set H, id, fun F _ => F ∩ Ghost.possible (R p.1 p.2)⟩

/-- Guess the output, test the relation and jump to the stoup with that output. -/
def guess : Lbl sig [] (.arr (.base true)) (.arr (.base false)) :=
  .lam (.op .any .unit (.op .test (.pair (.var (.s .z)) (.var .z))
    (.app .stoup (.var (.s .z)))))

end Silmaril.SSA.PowersetComparison.Logical
