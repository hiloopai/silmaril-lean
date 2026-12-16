module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStuck.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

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

section Names

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_dead_names (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (h : (sys M sem E).Dead (D', σ, q)) : (sys M sem E).Dead (D, σ, q) := by
  have h₁ : (sys M sem E).Dead (D ∪ D', σ, q) :=
    (fewer_sim (M := M) (sem := sem) (E := E)).dead
      (u := (D ∪ D', σ, q)) (v := (D', σ, q)) ⟨Finset.subset_union_right, rfl⟩ h
  refine (more_sim hW hE hsem hK.env D').dead (u := (D, σ, q)) (v := (D ∪ D', σ, q))
    ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩ h₁
  rw [one_smul, one_smul, FinPerm.map_eq_of_fixes fun a _ => FinPerm.one_apply a]

end Names

section Roots

variable {E : Env 𝔸 W Fml X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_dead_rel {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
    {σ τ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸} {q : E.Q} (hR : PRel Rt Eq σ τ)
    (hh : ∀ s c c' p, σ.pool.val s = some (c, p) → τ.pool.val s = some (c', p) → Head Rt Eq c c')
    (h : (sys M sem E).Dead (D, τ, q)) : (sys M sem E).Dead (D, σ, q) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, p, ht⟩
    obtain ⟨c', ht', -⟩ := hR.thr ht
    have hd := hh t _ c' p ht ht'
    generalize hc : (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = c at hd
    cases hd with
    | ret _ => exact Tree.bot_ne_ret _ hc
    | node _ => exact Tree.bot_ne_node _ _ hc
  · rintro u' (hs | ⟨acc, hm⟩)
    · cases hs with
      | @mk _ _ σ' _ s B N z hF hst hd =>
        obtain ⟨τ', hst', -⟩ := hst.rel hR (fun c c' p h₁ h₂ _ => hh s c c' p h₁ h₂)
        exact h.2 _ (Or.inl (EStep.mk (hR.fitsAt hF) hst' hd))
    · cases hm with
      | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit hd =>
        obtain ⟨l', τ', hmv', hR', hl⟩ := hmv.rel hR
        have el : l' = l := by cases hl <;> first | rfl | (rename_i hx; rw [hx])
        subst el
        exact h.2 _ (Or.inr ⟨acc, EMove.mk (hR.fitsAt hF) hmE hmv' (hR'.fits_iff.2 hfit) hd⟩)

end Roots

section Halt

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_dead_of_step_free {H : E.Q → Prop} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hb : ¬ σ.AtBot) (hns : ∀ s', ¬ (sys M sem E).step (D, σ, q) s') :
    (sys M sem (E.halt H)).Dead (D, σ, (q, true)) := by
  refine ⟨hb, ?_⟩
  rintro s' (hs | ⟨acc, hm⟩)
  · obtain ⟨u', hu', -⟩ := (halt_sim (M := M) (sem := sem) H).step _ _ s' rfl hs
    exact hns u' hu'
  · have hm' : EMove sem (E.halt H).part (fun x B N l x' => (E.halt H).move x B N l acc x')
        (D, σ, (q, true)) s' := hm
    cases hm' with
    | mk _ hmE _ _ _ => exact Bool.noConfusion hmE.1

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem StuckAt.proof_of_halt {H : E.Q → Prop} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {x x' : (E.halt H).Q} (h : StuckAt M sem (E.halt H) D σ x x') :
    ∃ D' σ', (sys M sem E).Reach (D, σ, x.1) (D', σ', x'.1) ∧ σ'.pool.dom ≠ ∅ ∧ ¬ σ'.AtBot ∧
      ∀ s', ¬ (sys M sem E).step (D', σ', x'.1) s' := by
  obtain ⟨D', σ', hr, hne, hb, hd⟩ := h
  obtain ⟨_, hr', rfl⟩ := (halt_sim (M := M) (sem := sem) H).reach
    (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr
  refine ⟨D', σ', hr', hne, hb, fun s' hs => ?_⟩
  cases hs with
  | @mk _ _ σ'' _ t B N z hF hst hdj =>
    exact hd _ (Or.inl (EStep.mk (part := (E.halt H).part) (q := x') hF hst hdj))

end Halt

section Beside

variable {E : Env 𝔸 W Fml X} {F : E.Q → Prop}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 X] in
theorem proof_dead_beside_iff :
    (sys M sem (E.beside M sem F)).Dead v ↔ ((W3 M sem E).apart fun v => F v.2.2.2.2).Dead v := by
  rw [sys_beside]
  exact Iff.rfl

end Beside

section Replace

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem LeSRev.proof_replace_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeSRev M sem Sp s c c' p) (hst : ShowsStuckS M sem Sp s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D (σ.setThr t c' p) q q' := by
  rintro q' ⟨D', σ', hr, hne, hdead⟩
  -- the start, as in `LeSRev.replace`
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := replace_start ht hG.fits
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
    obtain ⟨z, hF⟩ := hG.fits
    exact fun hm => Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
  have hJ : JRel sem E (D, σ, q)
      (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (Split.start ht hto) hside hG.fits (Finset.Subset.refl _) hids'
  have hJ₂ : JRel sem E (D, σ.setThr t c' p, q)
      (D, Cfg.one σ.toTbl t c' p (σ.tok.val t),
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (hrest c').1 hside (hrest c').2 (Finset.Subset.refl _) hids'
  have hStart : Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t)
      (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    ⟨hK.env.beside hW hM hE hI hsem fun _ _ _ h => h, htD, hT, hp, ho, hx⟩
  have hK₂ : Known E D (σ.setThr t c' p) q :=
    hK.setThr ht (h.safe'.supports.mono (Finset.coe_subset.2 hsD))
  have hG₂ : GoodRev M sem D (σ.setThr t c' p) (E.part q) := hG.setThr ht h.safe' hsD hSp
  -- the stuck state, as a state of `{t ↦ c}` beside the other threads
  obtain ⟨v', hr₁, hJ', hD', -⟩ := (split_simRev hW).reach
    (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ GoodRev M sem u.1 u.2.1 (E.part u.2.2))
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
        obtain ⟨-, D₂, hr₂⟩ := h.shows.ends (E.beside M sem fun _ => False) D _ t σ.toTbl
          (σ.tok.val t) hsD hStart hSp hfit₁ _ _ hends
        have hK' : Known (E.beside M sem fun _ => False) D₂ σ₁' (σ₂', g₁', q') :=
          Known.reach hW hr₂
            (hStart.known (h.safe'.supports.mono (Finset.coe_subset.2 hsD)))
        refine ⟨D₂, σ₁', hr₂, proof_dead_names hW hE hsem hK' (proof_dead_beside_iff.2 hdeadA), Or.inr ?_⟩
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
          ⟨D₁, σ₁', reach_beside_iff.2 hr₁, he₁, proof_dead_beside_iff.2 hdeadA⟩
        obtain ⟨D₂, σ₁'', hr₂, hne₂, hdead₂⟩ := hst (E.beside M sem fun _ => False) D _ t
          σ.toTbl (σ.tok.val t) hsD hStart hSp hfit₁ _ hstuck
        exact ⟨D₂, σ₁'', hr₂, hdead₂, Or.inl hne₂⟩
    obtain ⟨D₂, σ₁'', hr₂, hdead₂, hne₂⟩ := key
    -- it is a run of the pool with `c'`
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
      (reach_beside_iff.1 hr₂)
    have hK₃ := Known.reach hW hr₃ hK₂
    have hG₃ := GoodRev.reach hr₃ hG₂
    cases hJ₃ with
    | @mk D₃ _ σ'' _ _ _ _ hsp'' hside'' hfit'' hsub'' hids₃ =>
      have hdeadJ : (W3 M sem E).joined.Dead (D₂, σ₁'', (σ₂', g₁', q')) :=
        (Sys3.dead_apart_iff (F := fun _ => False)).2 ⟨proof_dead_beside_iff.1 hdead₂, hbot₂⟩
      have hdead₃ : (sys M sem E).Dead (D₂, σ'', q') :=
        (split_simRev hW).dead
          (R := fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ GoodRev M sem u.1 u.2.1 (E.part u.2.2))
          (u := (D₂, σ'', q')) (v := (D₂, σ₁'', (σ₂', g₁', q')))
          ⟨JRel.mk hsp'' hside'' hfit'' (Finset.Subset.refl _) hids₃, rfl, hG₃.mono hsub''⟩
          hdeadJ
      refine ⟨D₃, σ'', hr₃, ?_, proof_dead_names hW hE hsem hK₃ hdead₃⟩
      rcases hne₂ with hne₁ | hne₂
      · exact fun he => hne₁ (Finset.subset_empty.1 (he ▸ hsp''.pool_sub_left))
      · exact fun he => hne₂ (Finset.subset_empty.1 (he ▸ hsp''.pool_sub_right))

end Replace

end Pool

end SSA
