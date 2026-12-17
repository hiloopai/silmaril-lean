module

import Silmaril.SSA.SameToken.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)
at `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`. Independent tests on
the standard SC heap. See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.Pool.SameToken.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open SameToken.Example
open scoped Pointwise ProdAlg

noncomputable section

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

private abbrev alternatives (o : Obs) : Set (LPart ℕ (Heap ℕ) T.Fml) :=
  {input 2 1 o (.num 0)} ∪ {input 2 1 o (.num 1)}

private theorem exact_zero (s : Finset ℕ) :
    let c := region.den (((), 1), 2)
    let Q := post 2 1 (.obs 0 ∅)
    Uniform Q s c (Q (.num 0)) ∧ Uniform Q s c (Q (.num 1)) ∧
      Pointwise Q s c (alternatives (.obs 0 ∅)) ∧ ¬ Uniform Q s c (alternatives (.obs 0 ∅)) := by
  rw [region_den]
  exact counterexample Nat.zero_ne_one (Obs.allows_self 0 ∅) 2 1 s

private theorem absent (s : Finset ℕ) :
    Pointwise (post 2 1 .none) s (probe 2 1) (alternatives .none) ∧
      ¬ Uniform (post 2 1 .none) s (probe 2 1) (alternatives .none) :=
  (counterexample Nat.zero_ne_one (Obs.allows_none 0 ∅) 2 1 s).2.2

-- This includes both ghost slices and arbitrary values at the exit handler.
private theorem admitted (l : SSA.Std.sigD16.LTy) (ℓ a : ℕ) (v : Val ℕ) (D : Finset ℕ) :
    let q := input ℓ a (.obs 0 ∅) v
    Precise T.sem (protects a v) ∧ SSA.Std.statePart (Heap.single a v) ∈ T.sem (protects a v) ∧
      HasStart (model ℕ).sig ((model ℕ).lab l) T.sem D q.1 ∧ q.2.Allows 0 ∅ ∧
      ∀ m O, q.2.Allows m O → m = 0 ∧ HeldInv T.lvl q.1 O ∧ heldLevels T.lvl q.1 = (↑O : Set ℕ) := by
  obtain ⟨nh, levels, fit⟩ := entry l ℓ a (.obs 0 ∅) v D
  refine ⟨thr_precise _, rfl, fit, Obs.allows_self .., fun m O h => ?_⟩
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp h
  exact ⟨rfl, nh.heldInv, levels.trans Finset.coe_empty.symm⟩

-- Individually fitting inputs need not be subparts of a common physical part.
private theorem alternatives_disagree (p : Part ℕ (Heap ℕ) T.Fml) :
    ¬ (Sub (input 2 1 (.obs 0 ∅) (.num 0)).1 p ∧ Sub (input 2 1 (.obs 0 ∅) (.num 1)).1 p) := by
  rintro ⟨h, k⟩
  have eq := Option.some.inj ((cell_full_sub h).symm.trans (cell_full_sub k))
  cases congrArg (fun c => c.fml.body) eq

-- The principal starts with no lock and the top ceiling. Neither zero input is initial.
private theorem initial (h : Heap ℕ) (s : Finset ℕ) :
    (SSA.Std.statePart h, Obs.obs ⊤ ∅) ∉ alternatives (.obs 0 ∅) ∧
      Uniform (post 2 1 (.obs ⊤ ∅)) s (probe 2 1) (alternatives (.obs ⊤ ∅)) := by
  refine ⟨?_, (uniform_iff Nat.zero_ne_one ⊤ 2 1 s).mpr (WithTop.coe_lt_top 0)⟩
  rintro (eq | eq) <;> exact (WithTop.coe_lt_top 0).ne' (Obs.obs.inj (congrArg Prod.snd eq)).1

-- For each content, reach the physical projection beside the empty observer.
private theorem from_empty (i : ℕ) :
    let E := Env.still ((model ℕ).lab K) (SSA.Std.statePart (emp : Heap ℕ))
    let c := Cfg.closed 0 (allocateProbe i) (SSA.Std.statePart (emp : Heap ℕ))
    let d := Cfg.one (table 2 1 i) 0 (probe 2 1) (input 2 1 (.obs 0 ∅) (.num i)).1 none
    Supports (∅ : Set ℕ) (allocateProbe i) ∧ Fits T.sem c (E.part PUnit.unit) ∧
      (sys (model ℕ).Mt T.sem E).SReach ({0}, c, PUnit.unit) ({2, 1, 0}, d, PUnit.unit) ∧
      Fits T.sem d (E.part PUnit.unit) :=
  ⟨allocateProbe_supported i, (reachable (ℓ := 2) (a := 1) (t := 0) i (by decide) (by decide) (by decide)).2⟩

open Iteration in
private theorem fixTotal_fails :
    WellFounded TotalBounds.Example.decrease ∧ Lab result handler result ∧
      Lab roundPost Iteration.body.wkG Iteration.entry ∧ V4b3f8f5b.SC.CEffLabR result handler result ∧
      V4b3f8f5b.SC.CEffLabR roundPost Iteration.body.wkG Iteration.entry ∧
      V4b3f8f5b.SC.CEffLabR result loop Iteration.entry.ex ∧ ¬ Lab result loop Iteration.entry.ex :=
  ⟨TotalBounds.Example.wf, handler_total, body_total, handler_effect, body_effect, loop_effect, not_loop⟩

end
end SSA.Pool.SameToken.Client
