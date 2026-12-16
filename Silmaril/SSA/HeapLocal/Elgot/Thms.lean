module

public import Silmaril.SSA.HeapLocal.Elgot.Defs

import Silmaril.Proofs.SSA.HeapLocal.Elgot

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} (D : Obj A)

theorem union_ctx {f : ℕ → K X Y} {g : K X Y} (h : UnionGraph f g) :
    UnionGraph (fun n => ctx D (f n)) (ctx D g) :=
  Proofs.union_ctx D h

/-- The Elgot strength law, with the separating tensor as context. -/
theorem iter_strength (f : K X (plus Y X)) : ctx D (iter f) = iter (loopCtx D f) :=
  Proofs.iter_strength D f

end Silmaril.SSA.HeapLocal
