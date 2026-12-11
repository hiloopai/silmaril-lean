module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Guarded.Term

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded
open Core

theorem Rows.valid_iff {I : TypeModel} {v s src ps} {a t : Ty ps.length} (r : Rows v s src ps a t)
    (N : Model (v.frag.sum (decl t))) (hd : N.reduct (v.data.comp Hom.left) = Data.model) :
    r.arms.Valid N ↔ r.Equations N :=
  Proofs.valid_iff r N hd

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded
