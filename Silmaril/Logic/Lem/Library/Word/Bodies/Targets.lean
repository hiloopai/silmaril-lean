module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence
public import Silmaril.Logic.Lem.Library.Word.Bodies.Operation
public import Silmaril.Logic.Lem.Library.Word.Bodies.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms

import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Targets
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Recurrence

/-! # Characterizing HOL4 and Isabelle/HOL definitions relative to the imported model -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Operation
open Core Elaboration

variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) (d : Operation)

theorem meaning : (d.parent s t).eval (d.term s t) = d.reference s :=
  Proofs.meaning s t d

variable (V : HOL4.FromLem.Family.Vocabulary 0)
local notation "H" => HOL4.FromLem.Family.define V (d.term s t) d.name

theorem hol4_iff (X : HOL4.Model (H).target)
    (red : X.reduct (H).inclusion = HOL4.FromLem.Family.parent V (d.term s t) (d.parent s t).runtime empty) :
    ((H).equation Fin.elim0).closed X = true ↔ HEq (((H).ref Fin.elim0).closed X) (d.reference s) :=
  Proofs.hol4_iff s t d V X red

theorem isabelle_iff (N : ToIsabelle.Table (Scalar.types base) ((d.parent s t).world.frag.sum (single ⟨0,d.ty⟩)))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable (d.parent s t).runtime) :
    (ToIsabelle.Declaration.equation (define (d.term s t)) _ .fresh).valid N ↔
      N _ (.inr .fresh) empty = ToIsabelle.nativeEquiv (Scalar.types base) empty d.ty (d.reference s) :=
  Proofs.isabelle_iff s t d N red

end Silmaril.Logic.Lem.Library.Word.Bodies.Operation

namespace Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence
open Core Elaboration
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) (r : Recurrence)

/-- The recursive symbol may have any interpretation. Agreement fixes only
the old table. Validity of the recursive equation pins down the new value. -/
theorem isabelle_iff (N : ToIsabelle.Table (Scalar.types base) (r.extended s t))
    (red : N.reduct Hom.left = ToIsabelle.encodeTable (r.parent s t).runtime) :
    (r.isabelle s t).valid N ↔
      N _ (.inr .fresh) empty = ToIsabelle.nativeEquiv (Scalar.types base) empty r.ty (r.reference base) :=
  Proofs.isabelle_iff s t r N red

open HOL4.FromLem
theorem hol4_iff (M : @Model (Scalar.types base) (r.extended s t))
    (red : @Model.reduct (Scalar.types base) _ _ Hom.left M = (r.parent s t).runtime)
    {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (r.extended s t) H) (X : HOL4.Model H)
    (std : @Standard _ (Scalar.types base) B X.families) (agree : Agrees L M X) :
    (r.hol4 s t L).closed X = true ↔ M _ (.inr .fresh) empty = r.reference base :=
  Proofs.hol4_iff s t r M red L X std agree

end Silmaril.Logic.Lem.Library.Word.Bodies.Recurrence
