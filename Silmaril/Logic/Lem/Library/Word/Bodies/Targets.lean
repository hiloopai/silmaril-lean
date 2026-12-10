module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Operation
public import Silmaril.Logic.Lem.Library.Word.Bodies.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms

import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Targets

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
