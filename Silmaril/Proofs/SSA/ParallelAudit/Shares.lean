module

public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `lab-assertions-threads.md` §2.1.
Adapted from his proof of `Std.cellA_split` in `lean/SSA/Std/Assn.lean`.
See NOTICES/KrishnaswamiSSA for provenance and terms. -/

public section

namespace SSA.Std

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Γ : Ctx S}

theorem ParallelProofs.heldA_split {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    heldA r (e ▸ add_pos hq hq') hr v R =
      (heldA q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockA q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) := by
  refine Assn.ext fun γ => Set.ext fun p => ?_
  have hj : Join
      (cellAt q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) true v R γ)
      (cellAt q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) false v R γ)
      (cellAt r (e ▸ add_pos hq hq') hr true v R γ) :=
    join_cell ⟨rfl, rfl, e, fun h => Bool.false_ne_true h.2, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(_, Obs.none), (_, Obs.none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
    · show Join _ _ p.1
      rw [h1]
      exact hj
    · show Join Obs.none Obs.none p.2
      rw [h2]
      exact Obs.join_none_left _
  · rintro ⟨p₁, p₂, ⟨h1, h1'⟩, ⟨h2, h2'⟩, hj1, hj2⟩
    constructor
    · show p.1 = _
      have hj1' : Join p₁.1 p₂.1 p.1 := hj1
      rw [h1, h2] at hj1'
      exact join_func hj1' hj
    · show p.2 = _
      have hj2' : Join p₁.2 p₂.2 p.2 := hj2
      rw [h1', h2'] at hj2'
      exact join_func hj2' (Obs.join_none_left _)

end SSA.Std
