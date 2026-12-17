module

public import Silmaril.SSA.PoolScripts.Runs.Thms
public import Silmaril.SSA.PoolScripts.Replay.Thms
public import Silmaril.SSA.PoolScripts.Schedule.Thms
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

/-- Rejoin any replacement play on the standard heap. Each ambient event,
including a sibling outbox collection, is renamed in full. Sibling support
is needed only at the start. No bound on the number of forks is needed. -/
theorem replay {w : Script A (Heap A) (thr A).Fml X} {q : ℕ → Side (model A).sig E}
    {xs : ℕ → Core A (model A).sig (Heap A) (thr A).Fml X} {ps : ℕ → FinPerm A}
    {events : ℕ → Option (PoolTraces.Letter E)} {u₀ : Whole (model A).sig E}
    (hen : E.Named D) (back : Backing (model A).Mt (thr A).sem E w q)
    (trace : Prescribed (model A).Mt (thr A).sem E w q events)
    (h₀ : Supports (↑D : Set A) (q 0)) (down : ∀ j i, j < i → w.active i → w.active j)
    (hp : Play (model A).Mt (thr A).sem w D (fun π => ∀ a ∈ D, π a = a) xs ps)
    (hj : JRel (thr A).sem E u₀ ((xs 0).withEnv (q 0))) :
    let M := (model A).Mt
    let sem := (thr A).sem
    ∃ (us : ℕ → Whole (model A).sig E) (events' : ℕ → Option (PoolTraces.Letter E)), us 0 = u₀ ∧
      ∀ i, (∀ j < i, w.active j) → JRel sem E (us i) ((xs i).withEnv (ps i • q i)) ∧
        (w.active i → Image (ps (i+1)) (events i) (events' i) ∧
          ∃ r, (sys M sem E).SReach (us i) r ∧ Tick M sem E r (events' i) (us (i+1))) :=
  let hm := Designated.Ref.Model.mt_persAct SSA.Std.localActD16 (Heap.w1 (𝔸 := A))
  replay_trace Heap.w1 hm mt_equivariant (thr A).sem_smul hen back trace hp
    (back.agreement Heap.w1 hm mt_noInvent hen h₀ down hp) hj

end SSA.PoolScripts.Standard
