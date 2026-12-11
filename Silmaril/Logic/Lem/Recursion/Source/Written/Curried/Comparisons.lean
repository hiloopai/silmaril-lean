module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Rules
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Curried.Numbers
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Curried.Ordered

/-! # Characterize the row semantics at every candidate primitive assignment -/

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding}
  {ps : List String} {a t : Ty ps.length} {I : TypeModel}

theorem ordered_premises (k : Spine.Ordered.Template w.frame s b ps a t) :
    (ordered k).premises s = k.premises := Proofs.ordered_premises k

theorem iterate_premises (o : Iteration.Plan w.frame s b) :
    (iterate o).premises s = o.premises := Proofs.iterate_premises o

theorem natural_premises (o : NatMatch.Plan w.frame s b) :
    (natural o).premises s = o.premises := Proofs.natural_premises o

variable (M : Model w.frag)

theorem ordered_iff (k : Spine.Ordered.Template w.frame s b ps a t)
    (checked : ∀ c ∈ k.premises, c.Lowered (w := w)) (T : Model (Spine.decl t)) :
    (ordered k).Equations M T ↔ k.Equations (M.sum T) := Proofs.ordered_iff k M checked T

theorem natural_iff (o : NatMatch.Plan w.frame s b) (T : Model (Spine.decl o.kind.type)) :
    (natural o).Equations M T ↔ o.arms.Valid (M.sum T) := Proofs.natural_iff M o T

theorem indexed_iff (o : Signed.Plan w.frame s b) (T : Model (Spine.decl o.ty)) :
    (indexed o).Equations M T ↔ Signed.Valid o.body (M.sum T) := Proofs.indexed_iff M o T

theorem iterate_iff (o : Iteration.Plan w.frame s b) (T : Model (Spine.decl o.slot.type)) :
    (iterate o).Equations M T ↔ o.arms.Valid (M.sum T) := Proofs.iterate_iff M o T

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
