module

import Silmaril.SSA.UniformTotal.Thms

/-! Clients of the independent total-witness results for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/total-runs.md` §§3.4–4 (O1, O2),
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`. -/

namespace SSA.Pool.TotalBounds

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg Example
open scoped Pointwise ProdAlg

-- O1. Check every premise of the semantic step with the real ghost weakening,
-- lowered post and existential input, including effects.
example (o : Obs) (m : WithTop ℕ) (a : o.Allows m ∅) (ne : o ≠ before) :
    WellFounded decrease ∧
    Lab (result o) handler (result o) ∧ V4b3f8f5b.SC.CEffLabR (result o) handler (result o) ∧
    Lab (.prod (result o).wk ((entry o).lower decrease decrease_smul)) Example.body.wkG (entry o) ∧
    V4b3f8f5b.SC.CEffLabR (roundPost o) Example.body.wkG (entry o) ∧
    ¬ Lab (result o) (.fix handler Example.body) (entry o).ex :=
  ⟨wf, handler_total o, handler_effect o, body_total o, body_effect o, not_loop a ne⟩

example : ¬ Lab (result (.obs 0 ∅)) loop (entry (.obs 0 ∅)).ex := two_ceilings

-- Even when the comparison, reservation, part, ceiling and lockset are fixed.
example (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) (D : Finset ℕ) (b : T.Tr ((model ℕ).lab K)) :
    ¬ (LeRet (model ℕ).Mt T.sem D (loop.den γ e) b (holding γ.2 before).1 ∧
      SafeAtT (result .none) γ D b (holding γ.2 .none) 1 ∅ ∧
      SafeAtT (result .none) γ D b (holding γ.2 before) 1 ∅) :=
  no_common (Obs.allows_none 1 ∅) (by intro eq; cases eq) γ e b D

example (γ : (model ℕ).env Γ) (e : (model ℕ).lab K) :
    Pointwise (T := T) ((result .none).at γ) (supp γ ∪ supp e)
      (loop.den γ e) ((entry .none).ex.at γ e) :=
  loop_pointwise .none γ e

-- O2. ExitsAt and the unit predicate are both part of CEffRegR.
example : Reg out done pre ∧ V4b3f8f5b.SC.CEffRegR out done pre Fx.one ∧ Fx.one.ro ∧
    ¬ Reg (((out.and pre).star .emp).seq Fx.one) done ((pre.and pre).star .emp) :=
  ⟨done_total, done_effect, trivial, not_done⟩

example (D : Finset ℕ) (ℓ : ℕ) :
    HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D (holding ℓ before).1 ∧
    before.Allows 1 ∅ ∧ ¬ HeldInv T.lvl (holding ℓ before).1 ∅ :=
  ⟨fits before, Obs.allows_self .., missing_level before⟩

local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- At a compatible standard holding, the original exit assertion may inspect the lockset.
example {l : SSA.Std.sigD16.LTy} {Post : PostL T l} {s : Finset ℕ}
    {c : T.Tr ((model ℕ).lab l)} {P J F : Set (LPart ℕ (Heap ℕ) T.Fml)}
    (h : Pointwise Post s c P)
    (ok : ∀ q ∈ P ∩ J, q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O)
    (ro : ∀ q ∈ P ∩ J, RoR (model ℕ).Mt T.sem (s ∪ supp q.1) c q.1)
    (fit : ∀ q ∈ P ∩ J, HasStart (model ℕ).sig ((model ℕ).lab l) T.sem (s ∪ supp q.1) q.1) :
    Pointwise (T := T) (fun x => star (Post x ∩ J) F) s c (star (P ∩ J) F) :=
  pointwise_roInv_held Heap.w1 thr_noHeld h ok ro fit

end SSA.Pool.TotalBounds
