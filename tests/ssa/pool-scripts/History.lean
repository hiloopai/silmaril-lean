module

import Silmaril.SSA.PoolScripts.Thms

namespace SSA.PoolScripts.Client

open Nom Pool Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

local notation "M" => Designated.Ref.Model.Mt (model A)
local notation "F" => Designated.Ref.ThrModel.Fml (thr A)
local notation "sem" => Designated.Ref.ThrModel.sem (thr A)

open PoolTraces.History

/-- Coverage of a single projected prefix suffices. There is no finite-word
length, infinite-progress assumption or comparison of thread trees. -/
example {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q] {w : Script A (Heap A) F X}
    {q : ℕ → Side (model A).sig E} {events : ℕ → Option (PoolTraces.Letter E)}
    {σ : Cfg A (model A).sig (Heap A) F X} {u : Whole (model A).sig E} {D : Finset A} {n : ℕ}
    (hen : E.Named D) (hq : Supports (↑D : Set A) (q 0)) (vis : Visible w D)
    (back : Backing M sem E w q) (tr : Prescribed M sem E w q events)
    (hj : JRel sem E u (D, σ, q 0))
    (covers : Covers M sem (w.test D) D σ (w.atPos D 0) (w.atPos D n)) :
    ∃ d τ v, Along M sem (w.test D) (w.history D (fun π => ∀ a ∈ D, π a = a) n)
        (D, σ, w.atPos D 0) (d, τ, w.atPos D n) ∧
      Along M sem E (ambientHistory events n) u v ∧ JRel sem E v (d, τ, q n) := by
  obtain ⟨d, τ, hr⟩ := covers
  have selected := (reach_literal_iff (s := (D, σ)) (t := (d, τ)) vis).mp hr
  obtain ⟨v, rel, outside⟩ := assemble_literal (s := (D, σ)) (t := (d, τ))
    Heap.w1 (Designated.Ref.Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_noInvent mt_equivariant (thr A).sem_smul hen back tr hq hj hr
  exact ⟨d, τ, v, selected, outside, rel⟩

end SSA.PoolScripts.Client
