module

public import Silmaril.SSA.Refinement.UniformSwap.Paths.Defs

/-!
# Single-thread schedules at two inputs of the same projected value

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.pool T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

namespace Proofs

theorem feedback_histories (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    {γ : I.env Γ} {x : I.lab m} {q : LPart A W T.Fml} (hx : q ∈ M.at γ x)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D)
    {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
    {U : Tbl A W T.Fml} {i : A} {o : Option T.Fml} {z : E.Q}
    (start : Start E D U i q.1 o z)
    (fit : Fits T.sem (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) (E.part z)) :
    let σ := Cfg.one U i ((CTm.fix s t).den γ x) q.1 o
    let σ' := Cfg.one U i ((h.ssubst (.fix s t')).den γ x) q.1 o
    FiniteInclusion I.Mt T.sem E D σ σ' z ∧ Inclusion I.Mt T.sem E D σ' σ z := by
  obtain ⟨fin, rev⟩ := feedback_partial he hi hw hl pure hs ht ht' hh eq γ x q hx D dx start.part
  refine ⟨finite_inclusion fin ?_ (Finset.Subset.refl _) start (stopOk_empty _) fit,
    shows_iff_coherent.mp rev.shows E D z i U o (Finset.Subset.refl _) start (stopOk_empty _) (fits_one_iff.mp fit)⟩
  intro F act z z' st fits
  exact (feedback_divAt he hi hw hl pure hs ht ht' hh eq hf hx dx st fits).mp

theorem fiber_histories (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    {γ : I.env Γ} {x y : I.lab m} {q : LPart A W T.Fml}
    (hx : q ∈ M.at γ x) (hy : q ∈ M.at γ y) (same : h.den γ x = h.den γ y)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D) (dy : supp γ ∪ supp y ⊆ D)
    {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
    {U : Tbl A W T.Fml} {i : A} {o : Option T.Fml} {z : E.Q}
    (start : Start E D U i q.1 o z)
    (fit : Fits T.sem (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) (E.part z)) :
    FiniteInclusion I.Mt T.sem E D (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o)
      (Cfg.one U i ((CTm.fix s t).den γ y) q.1 o) z := by
  apply finite_inclusion (finite_fiber he hi hw hl pure hs ht ht' hh eq hx hy same dx dy start.part)
    _ (Finset.Subset.refl _) start (stopOk_empty _) fit
  intro F act z z' st fits dv
  have proj := (feedback_divAt he hi hw hl pure hs ht ht' hh eq hf hx dx st fits).mp dv
  rw [CTm.den_ssubst_lab, same, ← CTm.den_ssubst_lab] at proj
  exact (feedback_divAt he hi hw hl pure hs ht ht' hh eq hf hy dy st (fits_one_iff.mp fits)).mpr proj

omit he hi hw hl pure hs ht ht' hh eq in
private theorem swap_keys {γ : I.env Γ} {x : I.lab m} {q : LPart A W T.Fml} {y : I.lab m'}
    {a b : A} {D : Finset A} (hx : q ∈ M.at γ x) (hy : h.den γ x = Tree.ret y)
    (ha : a ∉ supp γ ∪ supp y ∪ supp q.1) (hd : supp γ ∪ supp x ∪ supp q.1 ⊆ D) (hb : b ∉ D) :
    let w := FinPerm.swap a b • x
    q ∈ M.at γ w ∧ h.den γ w = Tree.ret y ∧ supp γ ∪ supp w ⊆ insert b D := by
  let π := FinPerm.swap a b
  obtain ⟨e, p⟩ := Finset.union_subset_iff.mp hd
  obtain ⟨g, j⟩ := Finset.union_subset_iff.mp e
  have z : supp y ⊆ D := by
    have := (h.funSupports_den γ).apply_of g (supports_iff_supp.mpr j)
    rw [hy] at this
    exact supp_of_supports_ret this
  have fixed : ∀ i ∈ supp γ ∪ supp y ∪ supp q.1, π i = i := fun _ hi =>
    FinPerm.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hi))
      (fun h => hb (h ▸ Finset.union_subset (Finset.union_subset g z) p hi))
  have gg : π • γ = γ := smul_eq_of_fixes_supp fun _ h => fixed _ (by simp [h])
  have yy : π • y = y := smul_eq_of_fixes_supp fun _ h => fixed _ (by simp [h])
  have pp : π • q.1 = q.1 := smul_eq_of_fixes_supp fun _ h => fixed _ (by simp [h])
  have qq : π • q = q := Prod.ext pp rfl
  have valid := LTyR.at_smul_mem π M γ x q hx
  rw [gg, qq] at valid
  have out := CTm.den_smul π h γ x
  rw [gg, hy, Tree.smul_ret, yy] at out
  refine ⟨valid, out.symm, Finset.union_subset (g.trans (Finset.subset_insert _ _)) ?_⟩
  rw [supp_smul]
  rintro i hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
  change FinPerm.swap a b k ∈ _
  by_cases h : k = a
  · rw [h, FinPerm.swap_apply_left]; exact Finset.mem_insert_self _ _
  · rw [FinPerm.swap_apply_of_ne_of_ne h (fun (e : k = b) => hb (e ▸ j hk))]
    exact Finset.mem_insert_of_mem (j hk)

theorem feedback_failure_iff (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m')) :
    ¬ CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      SeparatesSwap M (.fix s t) h := by
  rw [feedback_iff_swaps he hi hw hl pure hs ht ht' hh eq]
  constructor
  · intro bad
    by_contra no
    apply bad
    intro γ x q y a hx hy ax ha D hd b hb
    obtain ⟨hy', proj, dy⟩ := swap_keys hx hy ha hd hb
    obtain ⟨dx, dp⟩ := Finset.union_subset_iff.mp (hd.trans (Finset.subset_insert b D))
    have safe := (feedback_partial he hi hw hl pure hs ht ht' hh eq γ x q hx _ dx dp).2.safe'
    have safe' := (feedback_partial he hi hw hl pure hs ht ht' hh eq γ _ q hy' _ dy dp).2.safe'
    have same := hy.trans proj.symm
    have fin := finite_fiber he hi hw hl pure hs ht ht' hh eq hx hy' same dx dy dp
    refine ⟨safe, safe', fin.ends, fin.covers, ?_, ?_⟩
    · intro E act V z i U o sub st _ fit z' dv
      have along := (feedback_divAt he hi hw hl pure hs ht ht' hh eq hf hx (dx.trans sub) st fit).mp dv
      rw [CTm.den_ssubst_lab, same, ← CTm.den_ssubst_lab] at along
      exact (feedback_divAt he hi hw hl pure hs ht ht' hh eq hf hy' (dy.trans sub) st (fits_one_iff.mp fit)).mpr along
    · intro E act V z i U o sub st _ fit inf
      by_contra reject
      apply no
      refine ⟨γ, x, q, y, a, b, hx, hy', hy, proj, ax, ha, fun hin => hb (hd hin),
        V, E, act, z, i, U, o, (Finset.insert_subset_insert b hd).trans sub, st, fit, ?_, ?_,
        inf_iff_marked.mp inf, reject⟩
      · exact fiber_histories he hi hw hl pure hs ht ht' hh eq hf hx hy' same (dx.trans sub) (dy.trans sub) st fit
      · exact fiber_histories he hi hw hl pure hs ht ht' hh eq hf hy' hx same.symm (dy.trans sub) (dx.trans sub) st
          (fits_one_iff.mp fit)
  · rintro ⟨γ, x, q, y, a, b, hx, _, hy, _, ax, ha, hb, D, E, act, z, i, U, o, hd, st, fit, _, _, marks, reject⟩ swaps
    let _ := act
    have cmp := swaps γ x q y a hx hy ax ha _ (Finset.Subset.refl _) b hb
    exact reject (cmp.shows.infs E D z i U o hd st (stopOk_empty _) fit (inf_iff_marked.mpr marks))

end Proofs

end SSA.Designated.Ref.UniformSwap
