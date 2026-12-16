module

public import Silmaril.SSA.GhostWitnesses.Order.Defs

import Silmaril.Proofs.SSA.GhostWitnesses.Order

/-! A variant of Neel Krishnaswami's exhale/exhale example, theory §5.3.
The location already occurs in a one-cell heap. Both orders have the
same exact empty-heap postcondition, in every frame. -/

public section

namespace SSA.GhostWitnesses.Order

open Nom SepAlg Ref Machine SSA.Std
open scoped Pointwise

/-- Both orders consume exactly the owned part in every frame. -/
theorem endpoints : TypReg post after pre ∧ TypReg post before pre :=
  Proofs.endpoints

/-- A free name from the original state can escape exactly in the
witness-first order. Taking the state away privatizes that name. -/
theorem not_exchange : ¬ AgreeReg after before pre :=
  Proofs.not_exchange

end SSA.GhostWitnesses.Order
