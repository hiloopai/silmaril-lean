module

public import Silmaril.SSA.PoolScripts.Runs.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms

/-! Script tests on Neel Krishnaswami's designated SC heap. -/

public section
namespace SSA.PoolScripts.Standard

open Nom Pool Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {E : Pool.Env A (Heap A) (thr A).Fml X} [MulAction (FinPerm A) E.Q]
  {D : Finset A} {σ : Cfg A (model A).sig (Heap A) (thr A).Fml X} {a : E.Q}

/-- Unif §4.15 (T1–3) for any initial thread selection of a known,
sound pool. Finite coverage retains the whole configuration. The infinite
test counts genuine outside marks. Divergence has no outside moves. -/
theorem scripts (keep : A → Bool) (hk : Known E D σ a)
    (hs : Sound (model A).Mt (thr A).sem E (D, σ, a)) :
    let M := (model A).Mt
    let sem := (thr A).sem
    ∃ g, let v : Apart (model A).sig E := (D, select keep σ, (others keep σ, g, a))
      JRel sem E (D, σ, a) v ∧
      (∀ τ b, (∃ d, (sys M sem E).Reach (D, σ, a) (d, τ, b)) ↔
        ∃ w n v' d, Visible w D ∧ Word M sem E v v' w n ∧ JRel sem E (d, τ, b) v') ∧
      ((sys M sem E).Inf (D, σ, a) ↔ ∃ w, Visible w D ∧ Stream M sem E v w ∧ w.marked) ∧
      ((sys M sem E).Div (D, σ, a) ↔ Divergent M sem E v) :=
  characterize Heap.w1 (Designated.Ref.Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_noInvent keep hk hs

end SSA.PoolScripts.Standard
