module

import Silmaril.SSA.PoolScripts.Thms

namespace SSA.PoolScripts.Client

open Nom Pool Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

local notation "M" => Designated.Ref.Model.Mt (model A)
local notation "F" => Designated.Ref.ThrModel.Fml (thr A)
local notation "sem" => Designated.Ref.ThrModel.sem (thr A)

/-- Replace a non-stopping entry thread on an endless script. Each stretch may
take a different number of steps. The full outside trace uses the play's renamings. -/
example {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q] {w : Script A (Heap A) F X}
    {q : ℕ → Side (model A).sig E} {xs : ℕ → Core A (model A).sig (Heap A) F X}
    {events : ℕ → Option (PoolTraces.Letter E)} {u : Whole (model A).sig E} {D : Finset A}
    {c c' : Tree (thrSigF A F (model A).sig).R X} {p : Part A (Heap A) F} {a : A}
    (hen : E.Named D) (hq : Supports (↑D : Set A) (q 0))
    (rc : Recording M sem E w xs q) (tr : Prescribed M sem E w q events) (live : ∀ i, w.active i)
    (ord : LeRet M sem D c c' p) (ha : a ∈ D) (hp : supp p ⊆ D)
    (hs : xs 0 = (D, Cfg.one Tbl.nil a c p none))
    (fit : Fits sem (Cfg.one Tbl.nil a c p none) (w.frame 0))
    (hj : JRel sem E u (D, Cfg.one Tbl.nil a c' p none, q 0)) :
    ∃ ys ps, ∃ (us : ℕ → Whole (model A).sig E) (es : ℕ → Option (PoolTraces.Letter E)),
      ys 0 = (D, Cfg.one Tbl.nil a c' p none) ∧ us 0 = u ∧
      Play M sem w D (fun π => ∀ x ∈ D, π x = x) ys ps ∧
      ∀ i, Image (ps (i+1)) (events i) (es i) ∧
        ∃ r, (sys M sem E).SReach (us i) r ∧ Tick M sem E r (es i) (us (i+1)) := by
  have down : ∀ j i, j < i → w.active i → w.active j := fun j _ _ _ => live j
  have vis := rc.toBacking.visible Heap.w1 (Designated.Ref.Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    mt_noInvent hen hq down
  have h := test_order (o := none) vis ord (Finset.Subset.refl D) ha Tbl.supports_nil hp
    (fun _ eq => by cases eq) (fun _ => rfl) fit
  obtain ⟨ys, ps, h₀, play⟩ := match_stream h.le live hs (fun i => rc.pass i (live i))
  obtain ⟨us, es, hu, run⟩ := Standard.replay hen rc.toBacking tr hq down play (by rw [h₀]; exact hj)
  exact ⟨ys, ps, us, es, h₀, hu, play, fun i => (run i fun j _ => live j).2 (live i)⟩

end SSA.PoolScripts.Client
