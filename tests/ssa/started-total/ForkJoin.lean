module

import Silmaril.SSA.KrishnaswamiStartedTotal.Thms
import Silmaril.SSA.TotalClosureBounds.Examples.Thms

/-!
Neel Krishnaswami's G1 fork/join. Independent application of the guarded SC
end theorem using the existing pointwise proof at the exact-cell post.
-/

namespace SSA.StartedTotal.ForkJoin

open Designated Designated.Ref Designated.SC Designated.SC.Std
open RunEffects.TotalInvariant Nom SepAlg
open scoped ProdAlg Pointwise

local instance : SepAlg (Tok ℕ T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

/-- The stoup fixes the lockset here. Use the pointwise witness directly. -/
theorem guarded : (V5f8fd950.Ref.scTotCl T).ValidReg target parallel start :=
  fun γ => V5f8fd950.Ref.scTotBelow_validAt_cl (strengthened_below γ)

private theorem token_at_exit {l : ℕ} {q : LPart ℕ (Heap ℕ) T.Fml}
    (h : q ∈ target.at (.unit, l) ()) : q.2 = Obs.obs ⊤ ∅ := by
  rw [target, LTyR.at_seq, LTyR.at_star, LTyR.at_and] at h
  obtain ⟨u, _, ⟨widePost, _⟩, rfl, frame⟩ := h
  rw [join_func frame (join_emp u)]
  obtain ⟨a, b, wa, tok, j⟩ := widePost
  have pair := j.2
  rw [wa.2, tok.2] at pair
  exact join_func pair (join_comm (Obs.join_none_right _))

/-- All schedules from the singleton heap, beside any compatible frame. -/
theorem scheduled (l : ℕ) :
    (model ℕ).Mt.withSched.TripleTotal (run (St.init (parallel.den (.unit, l)).forget))
      {Heap.single l (.num 0)} (Machine.plus {((), RunEffects.TotalInvariant.cell l 0)}) := by
  let y := ((), RunEffects.TotalInvariant.cell l 0)
  have sup : Supports (↑(supp (𝔸 := ℕ) y) : Set ℕ) ({y} : Set (Unit × Part ℕ (Heap ℕ) T.Fml)) :=
    fun π hπ => by rw [Set.smul_set_singleton, Pool.supports_iff_supp.mpr subset_rfl π hπ]
  refine V5f8fd950.SC.Pool.TotCl.run_tripleTotal (lvl := T.lvl) Heap.w1
    (Model.mt_persAct SSA.Std.localActD16 Heap.w1) (Model.mt_equivariant SSA.Std.equivariantD16)
    (Model.mt_noInvent SSA.Std.noInventD16 Heap.w1) T.sem_smul (Model.mt_not_blocked not_blocked)
    sup ?_
  rintro w rfl
  have hs := guarded (.unit, l) _ (admits l) _ Finset.subset_union_left
    Finset.subset_union_right ⊤ ∅ (Obs.allows_self _ _)
  refine ⟨_, ?_, V5f8fd950.SC.Pool.TotCl.conseq hs ?_ (fun _ _ => subset_rfl)⟩
  · have mem : supp (𝔸 := ℕ) (Heap.single l (Val.num 0)) ⊆
        supp (RunEffects.TotalInvariant.cell l 0) := by
      rw [RunEffects.TotalInvariant.cell, SSA.Std.statePart, supp_prod]
      exact Finset.subset_union_left
    exact mem.trans Finset.subset_union_right
  · rintro O _ ⟨x, p⟩ ⟨h, _⟩
    cases x
    exact ⟨Prod.ext rfl (exact_cell h), fun _ => (Obs.obs.inj (token_at_exit h)).2⟩

end SSA.StartedTotal.ForkJoin
