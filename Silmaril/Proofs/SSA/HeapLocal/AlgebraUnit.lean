module

public import Silmaril.SSA.HeapLocal.AlgebraUnit.Defs

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

theorem drop_pull (v : Arr b U V) (k : Hom V Z.A) :
    pull Z (ctx (HeapSlice.unit A H) v) ((dropLeft V).comp k) = (dropLeft U).comp (pull Z v k) := by
  rw [← pull_ret, ← pull_comp, ctx_unitor, pull_comp, pull_ret]

theorem drop_linear_iff (k : Chart X.A Z) :
    LinearRight (HeapSlice.unit A H) X Z ((dropLeft X.A).comp k) ↔
      (map b k).comp (act Z) = (act X).comp k := by
  rw [right_iff, drop_pull, drop_pull, pull_ret]
  exact ⟨fun h => (drop_inj h).symm, fun h => congrArg (dropLeft _).comp h.symm⟩

theorem insert_law (X : Alg A H b) :
    (map b (insertUnit X)).comp (act (tensorAlg (one A H b) X)) = (act X).comp (insertUnit X) := by
  apply (drop_linear_iff _).mp
  rw [insertUnit_fac]
  exact box_linear (seeds b _) X

end Silmaril.SSA.HeapLocal.Algebra.Proofs
