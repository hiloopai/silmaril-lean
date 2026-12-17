module

public import Silmaril.SSA.Krishnaswami.Thread.DetTotal.Thms
public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms
public import Silmaril.SSA.RunCong.Choice.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms

/-!
# A common nominal exit determines the order of deterministic base lifts

**Neel Krishnaswami**, *ssa-v2*, SC run effects and deterministic
segments. New Silmaril proof, 17 December 2026. The replay adapts
his `RefNom.agreeNom_of_det_total` in `lean/SSA/SC/Thread/DetTotal.lean`.
-/

public section

universe u

namespace SSA.RunEffects.CommonExit

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

section Base

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {D : Finset A} {b b' : Tree S.R X} {w : W} {z : Res A (X × W)}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hi : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)

include hw hp he h0 in
private theorem progress (hb : Supports (↑D : Set A) b) (hd : M.psiDet X D b w) :
    M.psiNb X D b w := by
  apply ClosedPoolSafety.mustNb_psiNb he hw hp ⟨D, hb⟩
  rintro ⟨c, w', a, k, reach, root, fault | ⟨_, _, _, block⟩⟩
  · exact psiDet_safe hd ⟨c, w', a, k, reach, root, fault⟩
  · exact h0 _ _ block

private theorem not_diverges (hd : M.psiDet X D b w) (hx : M.ExitsTo b w z) :
    ¬ M.Diverges b w := by
  obtain ⟨_, _, _, e, _⟩ := hx
  exact ((psiDet_iff.1 hd _ _ (join_emp w)).of_exit e).1

include hw hp he hi h0 in
/-- Run the target to completion first. Its result must fit the frames of
the source observer, even if the two runs allocate different private names. -/
private theorem first (hb : Supports (↑D : Set A) b) (hb' : Supports (↑D : Set A) b')
    (hs : supp w ⊆ D) (hd : M.psiDet X D b w) (hd' : M.psiDet X D b' w)
    (hx : M.ExitsTo b w z) (hx' : M.ExitsTo b' w z)
    (E : Env A W) [MulAction (FinPerm A) E.Q] (K : Finset A) (q : E.Q)
    (sub : D ⊆ K) (env : E.Named K) (state : Supports (↑K : Set A) q) (fit : E.Fits w q)
    (F : Finset A) :
    ∃ (B : Finset A) (x : X) (v : W), M.AExits E K b' w q B ∅ x v q ∧ Disjoint B (K ∪ F) ∧
      supp v ⊆ K ∪ B ∧ z = Res.mk B (x, v) ∧
      ∀ {C N : Finset A} {c : Tree S.R X} {v' : W} {q' : E.Q},
        M.ARuns E (K ∪ B) b w q C N c v' q' → E.Fits v q' := by
  have nb := progress hw hp he h0 hb hd
  have nb' := progress hw hp he h0 hb' hd'
  have nd := not_diverges hd hx
  obtain ⟨B, x, v, e, fresh, names, _, _⟩ :=
    exit_first he hi hw hp hb' hb' hs subset_rfl (RefNom.refl D b' w) nb' hd' nb'
      (not_diverges hd' hx') E K q sub env state fit F
  have eq := (psiDet_along hw hp hd' e).2.2 _ hx'
  obtain ⟨C, y, v', e', _, _, _, _⟩ :=
    exit_first he hi hw hp hb hb hs subset_rfl (RefNom.refl D b w) nb hd nb nd E K q sub env state fit ∅
  have same : M.AExitsTo E K b w q ∅ q (Res.mk B (x, v)) :=
    ⟨C, y, v', e', eq.symm.trans ((psiDet_along hw hp hd e').2.2 _ hx)⟩
  have known : AKnown E K b w q := ⟨env, hb.mono (Finset.coe_subset.2 sub), hs.trans sub, state⟩
  exact ⟨B, x, v, e, fresh, names, eq, fun run =>
    fits_of_exit he hw hp hd (nb emp w (join_emp w)).2 nd known sub fit same
      (fresh.mono_right Finset.subset_union_left) run⟩

include hw hp he hi h0 in
/-- A finite prefix on the source transfers to a *completed* target
with the same observer names and state. -/
private theorem replay (hb : Supports (↑D : Set A) b) (hb' : Supports (↑D : Set A) b')
    (hs : supp w ⊆ D) (hd : M.psiDet X D b w) (hd' : M.psiDet X D b' w)
    (hx : M.ExitsTo b w z) (hx' : M.ExitsTo b' w z)
    {E : Env A W} [MulAction (FinPerm A) E.Q] {K : Finset A} {q : E.Q}
    (sub : D ⊆ K) (env : E.Named K) (state : Supports (↑K : Set A) q) (fit : E.Fits w q)
    {C N : Finset A} {c : Tree S.R X} {r : W} {q' : E.Q}
    (run : M.ARuns E K b w q C N c r q') :
    M.AExitsTo E K b' w q N q' z := by
  obtain ⟨B, x, v, e, fresh, names, eq, fits⟩ :=
    first hw hp he hi h0 hb hb' hs hd hd' hx hx' E K q sub env state fit (C ∪ N)
  have dis : Disjoint (C ∪ N) (K ∪ B) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨run.disjoint.mono_right Finset.subset_union_left, run.names_disjoint⟩,
        (fresh.mono_right Finset.subset_union_right).symm⟩
  have tail := (run.change dis).ret_along (x := x) subset_rfl names fits
  have full := e.runs.trans (by rwa [Finset.union_empty])
  rw [Finset.union_empty, Finset.empty_union] at full
  exact ⟨B, x, v, full.exits rfl, eq⟩

include hw hp he hi h0 in
private theorem refNom (hb : Supports (↑D : Set A) b) (hb' : Supports (↑D : Set A) b')
    (hs : supp w ⊆ D) (hd : M.psiDet X D b w) (hd' : M.psiDet X D b' w)
    (hx : M.ExitsTo b w z) (hx' : M.ExitsTo b' w z) :
    M.RefNom D b b' w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro E _ K q sub env state fit N q' _ ⟨B, x, v, e, rfl⟩
    rw [← (psiDet_along hw hp hd e).2.2 _ hx]
    exact replay hw hp he hi h0 hb hb' hs hd hd' hx hx' sub env state fit e.runs
  · intro E _ K q sub env state fit q' cov
    obtain ⟨_, _, _, _, run⟩ := aCovers_iff.1 cov
    obtain ⟨_, _, _, e, _⟩ := replay hw hp he hi h0 hb hb' hs hd hd' hx hx' sub env state fit run
    exact e.runs.covers
  · intro E _ K q sub env state fit q' div
    exact (not_diverges hd hx (div.diverges_alone hw hp (psiDet_safe hd))).elim
  · intro E _ K q sub env state fit inf
    obtain ⟨B, x, v, e, _, names, _, fits⟩ :=
      first hw hp he hi h0 hb hb' hs hd hd' hx hx' E K q sub env state fit ∅
    have known : AKnown E K b w q := ⟨env, hb.mono (Finset.coe_subset.2 sub), hs.trans sub, state⟩
    have moved : M.AInfs E (K ∪ B) b w q :=
      inf.change he hi hw known subset_rfl Finset.subset_union_left
    have tail := AInfs.ret_along (x := x) subset_rfl names fits moved
    exact e.runs.infs (by rwa [Finset.union_empty])

end Base

open Pool

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {b b' : Tree S.R X} {z : Res A (X × W)}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅)
  (hb : Supports (↑D : Set A) b) (hb' : Supports (↑D : Set A) b')
  (hd : M.Det b {p.1}) (hd' : M.Det b' {p.1})
  (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b) p)
  (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b') p)
  (hx : M.ExitsTo b p.1 z) (hx' : M.ExitsTo b' p.1 z)

include hw hp he hi hs h0 hb hb' hd hd' hv hv' hx hx'

theorem equivRet : EquivRet M sem D (Tree.thrF b) (Tree.thrF b') p := by
  -- Reserve the part's names for the segment comparison only.
  let K := D ∪ supp p
  have sub : D ⊆ K := Finset.subset_union_left
  have part : supp p ⊆ K := Finset.subset_union_right
  have state : supp p.1 ⊆ K :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := A) p.1 p.2 ▸ Finset.subset_union_left).trans part
  have left := hb.mono (Finset.coe_subset.2 sub)
  have right := hb'.mono (Finset.coe_subset.2 sub)
  have agree : M.AgreeNom K b b' p.1 := agreeNom_iff.2
    ⟨refNom hw hp he hi h0 left right state hd hd' hx hx',
     refNom hw hp he hi h0 right left state hd' hd hx' hx⟩
  exact EquivR.forget hw he hs hv hv' (EquivRet.of_agreeNom_runs hw he hi hs h0
    part left right (hv.mono sub) (hv'.mono sub) agree)

end SSA.RunEffects.CommonExit
