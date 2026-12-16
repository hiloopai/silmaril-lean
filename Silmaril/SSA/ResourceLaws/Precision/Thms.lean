module

public import Silmaril.SSA.ResourceLaws.Precision.Defs

import Silmaril.Proofs.SSA.ResourceLaws.Precision

/-! Neel Krishnaswami's theory §5.3. A new counterexample to dropping
precision, with both endpoint triples. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Balance

open Nom SepAlg Machine Ref PrimitiveExchange
open scoped Pointwise

/-- Semantic endpoint typings do not license havoc idempotence or absorption. -/
theorem counterexample :
    ¬ Silmaril.SSA.FixIgnores.Precise part ∧
    TypReg (.arr .unit .top Fx.one) once .top ∧
    TypReg (.arr .unit .top Fx.one) (RTm.havoc part once) .top ∧
    ¬ AgreeReg (RTm.havoc part once) once .top :=
  Proofs.counterexample

end SSA.ResourceLaws.Balance
