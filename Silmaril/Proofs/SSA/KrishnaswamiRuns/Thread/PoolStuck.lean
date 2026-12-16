module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolReplace.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStuck.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

section Replace

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem ShowsLeS.proof_replace_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hc' : Supports (↑s : Set 𝔸) c')
    (hst : ShowsStuckS M sem Sp s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : Sound M sem E (D, σ, q)) (hG₂ : Sound M sem E (D, σ.setThr t c' p, q))
    (hSp : StopOk sem Sp (σ.tok.val t)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D (σ.setThr t c' p) q q' := by
  rintro q' ⟨D', σ', hr, hne, hdead⟩
  -- the start, as in `LeSRev.replace_via_sound`
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := replace_start ht hG.here.fits
  obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hK.pool ht
  have hT : Supports (↑D : Set 𝔸) σ.toTbl := Cfg.supports_tbl hK.pool
  have hσ₂ : Supports (↑D : Set 𝔸) (((σ.dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 htD)) (Finset.mem_coe.2 htD))
      Tbl.supports_nil
  have ho : ∀ Q, σ.tok.val t = some Q → supp Q ⊆ D := fun Q hQ =>
    (Cfg.supports_tok hK.pool hQ).2
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  have hx : Supports (↑D : Set 𝔸) (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    supports_pair hσ₂ (supports_pair hg₁ hK.state)
  have hids' : (((σ.dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪
      (((σ.dropThr t).dropTok t).withTbl Tbl.nil).out.dom ⊆ D := Cfg.ids_subset hσ₂
  have hto : t ∉ σ.out.dom := by
    obtain ⟨z, hF⟩ := hG.here.fits
    exact fun hm => Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
  have hJ : JRel sem E (D, σ, q)
      (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (Split.start ht hto) hside hG.here.fits (Finset.Subset.refl _) hids'
  have hJ₂ : JRel sem E (D, σ.setThr t c' p, q)
      (D, Cfg.one σ.toTbl t c' p (σ.tok.val t),
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (hrest c').1 hside (hrest c').2 (Finset.Subset.refl _) hids'
  have hStart : Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t)
      (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    ⟨hK.env.beside hW hM hE hI hsem fun _ _ _ h => h, htD, hT, hp, ho, hx⟩
  have hK₂ : Known E D (σ.setThr t c' p) q :=
    hK.setThr ht (hc'.mono (Finset.coe_subset.2 hsD))
  -- the stuck state, as a state of `{t ↦ c}` beside the other threads
  obtain ⟨v', hr₁, hJ', hD', -⟩ := (split_sim_sound hW).reach
    (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Sound M sem E u)
    ⟨hJ, rfl, hG⟩ hr
  have hdead₁ : (W3 M sem E).joined.Dead v' :=
    (merge_sim hW hM).dead (R := fun v u => JRel sem E u v) hJ' hdead
  cases hJ' with
  | @mk _ D₁ _ σ₁' σ₂' g₁' _ hsp' hside' hfit' hsub' hids'' =>
    obtain ⟨hdeadA, hbot₂⟩ := (Sys3.dead_apart_iff (F := fun _ => False)).1 hdead₁
    have hbot₂' : ¬ σ₂'.AtBot := hbot₂
    -- the run of `{t ↦ c'}` to a dead state at the same state of the environment
    have key : ∃ D₂ σ₁'', (sys M sem (E.beside M sem fun _ => False)).Reach
          (D, Cfg.one σ.toTbl t c' p (σ.tok.val t),
            (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) (D₂, σ₁'', (σ₂', g₁', q')) ∧
        (sys M sem (E.beside M sem fun _ => False)).Dead (D₂, σ₁'', (σ₂', g₁', q')) ∧
        (σ₁''.pool.dom ≠ ∅ ∨ σ₂'.pool.dom ≠ ∅) := by
      by_cases he₁ : σ₁'.pool.dom = ∅
      · -- `{t ↦ c}` has ended: so has `{t ↦ c'}`, at the same pool
        have hends : Ends M sem (E.beside M sem fun _ => False) D
            (Cfg.one σ.toTbl t c p (σ.tok.val t))
            (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) σ₁' (σ₂', g₁', q') :=
          ⟨he₁, D₁, reach_beside_iff.2 hr₁⟩
        obtain ⟨-, D₂, hr₂⟩ := h.ends (E.beside M sem fun _ => False) D _ t σ.toTbl
          (σ.tok.val t) hsD hStart hSp hfit₁ _ _ hends
        have hK' : Known (E.beside M sem fun _ => False) D₂ σ₁' (σ₂', g₁', q') :=
          Known.reach hW hr₂
            (hStart.known (hc'.mono (Finset.coe_subset.2 hsD)))
        refine ⟨D₂, σ₁', hr₂, dead_names hW hE hsem hK' (dead_beside_iff.2 hdeadA), Or.inr ?_⟩
        intro he₂
        refine hne (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 ((σ'.pool.hdom a).1 ha)
        rcases hsp'.pool.cases he with ⟨e₁, -⟩ | ⟨e₂, -⟩
        · exact Finset.notMem_empty a (he₁ ▸ FMap.mem_dom_of_eq_some e₁)
        · exact Finset.notMem_empty a (he₂ ▸ FMap.mem_dom_of_eq_some e₂)
      · -- `{t ↦ c}` is stuck: so is `{t ↦ c'}`
        have hstuck : StuckAt M sem (E.beside M sem fun _ => False) D
            (Cfg.one σ.toTbl t c p (σ.tok.val t))
            (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) (σ₂', g₁', q') :=
          ⟨D₁, σ₁', reach_beside_iff.2 hr₁, he₁, dead_beside_iff.2 hdeadA⟩
        obtain ⟨D₂, σ₁'', hr₂, hne₂, hdead₂⟩ := hst (E.beside M sem fun _ => False) D _ t
          σ.toTbl (σ.tok.val t) hsD hStart hSp hfit₁ _ hstuck
        exact ⟨D₂, σ₁'', hr₂, hdead₂, Or.inl hne₂⟩
    obtain ⟨D₂, σ₁'', hr₂, hdead₂, hne₂⟩ := key
    -- it is a run of the pool with `c'`
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
      (reach_beside_iff.1 hr₂)
    have hK₃ := Known.reach hW hr₃ hK₂
    have hG₃ := hG₂.reach hr₃
    cases hJ₃ with
    | @mk D₃ _ σ'' _ _ _ _ hsp'' hside'' hfit'' hsub'' hids₃ =>
      have hdeadJ : (W3 M sem E).joined.Dead (D₂, σ₁'', (σ₂', g₁', q')) :=
        (Sys3.dead_apart_iff (F := fun _ => False)).2 ⟨dead_beside_iff.1 hdead₂, hbot₂⟩
      have hdead₃ : (sys M sem E).Dead (D₂, σ'', q') :=
        (split_sim_sound hW).dead
          (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Sound M sem E u)
          (u := (D₂, σ'', q')) (v := (D₂, σ₁'', (σ₂', g₁', q')))
          ⟨JRel.mk hsp'' hside'' hfit'' (Finset.Subset.refl _) hids₃, rfl, hG₃.mono hsub''⟩
          hdeadJ
      refine ⟨D₃, σ'', hr₃, ?_, dead_names hW hE hsem hK₃ hdead₃⟩
      rcases hne₂ with hne₁ | hne₂
      · exact fun he => hne₁ (Finset.subset_empty.1 (he ▸ hsp''.pool_sub_left))
      · exact fun he => hne₂ (Finset.subset_empty.1 (he ▸ hsp''.pool_sub_right))

end Replace

end Pool

end SSA
