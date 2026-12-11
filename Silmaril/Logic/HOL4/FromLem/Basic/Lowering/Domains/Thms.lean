module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Domains

@[expose] public section

/-! # Simultaneous kernel evaluation of the checked comparison client -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains

open Lem

/-- The required names and source type interpretation are available
for every Standard development. -/
theorem available (T : Core.TypeModel) :
    ∃ (O : TypeOps) (B : Library O) (unused : O HOL4.FromLem.Datatype.Maybe.head = none),
      Word.free (pin B unused).ops ∧ ∃ H, @FromLem.Standard _ T (pin B unused).library H :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Domains.available T

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
variable {O : TypeOps} (B : Library O)
  (unused : O HOL4.FromLem.Datatype.Maybe.head = none)

variable (free : Word.free (pin B unused).ops)
variable (H : Families (pin B unused).ops)
  (std : @FromLem.Standard _ d.development.world.types (pin B unused).library H)

/-- One kernel model keeps the imported product operations and realizes
all six generated constants at every ground substitution. -/
theorem models (cs : Accepted d) :
    ∃ K : KernelModel (Word.ops (pin B unused).ops),
      K.restrict (Product.sig (library B unused free)) = Product.model (Word.standard H free std) ∧
      ∀ i, Realizes B unused free H std cs K i :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Domains.models B unused free H std cs

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains
