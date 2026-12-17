module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRConv.lean
   Revision af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem Env.Named.proof_ro_noMv {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : E.noMv.Named G where
  part π hπ q := hN.part π hπ q
  move _ _ _ _ _ _ _ _ h := h.elim
  known _ _ _ _ _ _ h := h.elim
  made _ _ _ _ _ _ _ _ _ h := h.elim
  fresh _ _ _ _ _ _ h := h.elim

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}

theorem Start.proof_ro_noMv [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (h : Start E D T t p o q) :
    Start E.noMv D T t p o q :=
  ⟨h.env.proof_ro_noMv, h.id, h.tbl, h.part, h.tok, h.state⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_ro_noMv_sreach {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E.noMv).Reach u u') : (sys M sem E).SReach u u' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ htr ih =>
    rcases htr with hs | ⟨acc, hm⟩
    · refine ih.tail ?_
      cases hs with
      | mk hF hst hd => exact EStep.mk (part := E.part) hF hst hd
    · cases hm with
      | mk _ hmE _ _ _ => exact hmE.elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_ro_noMv_div {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E.noMv).Div u) :
    (sys M sem E).Div u := by
  refine Sys.div_of (U := sys M sem E.noMv) (V := sys M sem E) (R := fun u v => v = u) ?_ ?_
    rfl h
  · rintro u _ u' rfl hs
    cases hs with
    | mk hF hst hd => exact ⟨_, EStep.mk (part := E.part) hF hst hd, rfl⟩
  · rintro u _ rfl hb
    exact hb

section Moves

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_ro_one_start {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} {σ₁ : Cfg 𝔸 S W Fml X}
    (h : Move sem (Cfg.one T t c p o) g l σ₁ g') (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ T₁ : Tbl 𝔸 W Fml, σ₁ = Cfg.one T₁ t c p o ∧
      Move sem (Cfg.one T t c' p o) g l (Cfg.one T₁ t c' p o) g' := by
  obtain ⟨T₁, tk₁, out₁, rfl, -, hm⟩ := Move.one (c := c) (tk := tokOne t o)
    (out := (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml))) (rest := emp) h c'
  cases h with
  | quiet _ => exact ⟨T, rfl, hm⟩
  | node _ _ => exact ⟨_, rfl, hm⟩
  | cont ho _ _ => cases ho

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_ro_emove_one {D₁ : Finset 𝔸} {q : E.Q} {acc : Bool}
    {s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D₁, Cfg.one T t c p o, q) acc s')
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ T' : Tbl 𝔸 W Fml, s'.2.1 = Cfg.one T' t c p o ∧ D₁ ⊆ s'.1 ∧
      Fits sem (Cfg.one T' t c' p o) (E.part s'.2.2) ∧
      (sys M sem E).move (D₁, Cfg.one T t c' p o, q) acc (s'.1, Cfg.one T' t c' p o, s'.2.2) := by
  have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q')
      (D₁, Cfg.one T t c p o, q) s' := hm
  cases hm' with
  | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit hd =>
    obtain ⟨T', rfl, hmv'⟩ := hmv.proof_ro_one_start c'
    exact ⟨T', rfl, Finset.subset_union_left.trans Finset.subset_union_left, fits_one_iff.1 hfit,
      EMove.mk (fitsAt_one_iff.1 hF) hmE hmv' (fits_one_iff.1 hfit) hd⟩

end Moves

section RetConv

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {e : X}

theorem LeRet.proof_ro_poolLe_done (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeRet M sem D c (Tree.ret e) p) [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    PoolLe M sem E D₁ (((Cfg.one T t (Tree.ret e) p o).dropThr t).putOut t e p)
      (Cfg.one T t c p o) q := by
  obtain ⟨-, D₂, hr⟩ := h.exists_end (E := E.noMv) E.noMv_no_move hD hK.proof_ro_noMv hF
  have hKr : Known E D₁ (Cfg.one T t (Tree.ret e) p o) q :=
    hK.known (h.valid'.sup.mono (Finset.coe_subset.2 hD))
  have hst : Step M sem (Cfg.one T t (Tree.ret e) p o) (E.part q) t ∅ ∅
      (((Cfg.one T t (Tree.ret e) p o).dropThr t).putOut t e p) :=
    Step.ret (FMap.val_single_self _ _)
  have hsup := hst.supports hW hKr.pool
  rw [Finset.union_empty] at hsup
  exact PoolLe.of_sreach hW hE hsem ⟨hK.env, hsup, hK.state⟩
    (hK.known (h.valid.sup.mono (Finset.coe_subset.2 hD))) (reach_names hr) (proof_ro_noMv_sreach hr)

theorem proof_ro_reach_ret_cases [MulAction (FinPerm 𝔸) E.Q] (c : Tree (thrSigF 𝔸 Fml S).R X)
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    (he : Supports (↑D₁ : Set 𝔸) (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R X))
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D₁, Cfg.one T t (Tree.ret e) p o, q) u') :
    (∃ T' : Tbl 𝔸 W Fml, u'.2.1 = Cfg.one T' t (Tree.ret e) p o ∧ D₁ ⊆ u'.1 ∧
      Start E u'.1 T' t p o u'.2.2 ∧ Fits sem (Cfg.one T' t c p o) (E.part u'.2.2) ∧
      (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (u'.1, Cfg.one T' t c p o, u'.2.2)) ∨
    (∃ (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml) (q₂ : E.Q), D₁ ⊆ D₂ ∧ Start E D₂ T₂ t p o q₂ ∧
      Fits sem (Cfg.one T₂ t c p o) (E.part q₂) ∧
      (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (D₂, Cfg.one T₂ t c p o, q₂) ∧
      (sys M sem E).Reach
        (D₂, ((Cfg.one T₂ t (Tree.ret e) p o).dropThr t).putOut t e p, q₂) u') := by
  induction hr with
  | refl => exact Or.inl ⟨T, rfl, Finset.Subset.refl _, hK, hF, Sys.Reach.refl _⟩
  | @tail b u' _ htr ih =>
    rcases ih with ⟨T', hb, hsub, hK', hF', hrc⟩ | ⟨D₂, T₂, q₂, hsub, hK₂, hF₂, hrc, hr₂⟩
    · obtain ⟨Db, σb, qb⟩ := b
      obtain rfl : σb = Cfg.one T' t (Tree.ret e) p o := hb
      have hKb : Known E Db (Cfg.one T' t (Tree.ret e) p o) qb :=
        hK'.known (he.mono (Finset.coe_subset.2 hsub))
      rcases htr with hs | ⟨acc, hm⟩
      · -- the step of `ret e`
        refine Or.inr ⟨Db, T', qb, hsub, hK', hF', hrc, ?_⟩
        have hs' : EStep M sem E.part (Db, Cfg.one T' t (Tree.ret e) p o, qb) u' := hs
        cases hs' with
        | @mk _ _ σ₂ _ s B N z hFz hst hd =>
          have hmem : s ∈ ({t} : Finset 𝔸) := hst.mem_pool
          obtain rfl := Finset.mem_singleton.1 hmem
          obtain ⟨-, rfl, rfl⟩ := hst.ret_inv (FMap.val_single_self _ _)
          have hz : supp z.1 ⊆ Db := hKb.supp_whole hFz
          rw [Finset.union_empty, Finset.union_eq_left.2 hz]
          exact Sys.Reach.refl _
      · -- a move of `E`
        obtain ⟨T'', hσ, hsub', hF'', hm'⟩ := proof_ro_emove_one hm c
        have hKu := hKb.move hm
        rw [hσ] at hKu
        exact Or.inl ⟨T'', hσ, hsub.trans hsub', hKu.start, hF'',
          hrc.trans (Sys.Reach.move hm')⟩
    · exact Or.inr ⟨D₂, T₂, q₂, hsub, hK₂, hF₂, hrc, hr₂.tail htr⟩

theorem LeRet.proof_ro_ret_conv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeRet M sem D c (Tree.ret e) p) : LeRet M sem D (Tree.ret e) c p := by
  refine ⟨h.valid', h.valid, showsLeS_iff.2 fun E _ D₁ q t T o hD hK _ hF => ?_,
    fun E _ D₁ q t T o _ _ _ hF q' hs => (not_stuckAt_ret' hF hs).elim⟩
  have hFc : Fits sem (Cfg.one T t c p o) (E.part q) := fits_one_iff.1 hF
  have he : Supports (↑D₁ : Set 𝔸) (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R X) :=
    h.valid'.sup.mono (Finset.coe_subset.2 hD)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the ends
    rintro σf q' ⟨hemp, Df, hr⟩
    rcases proof_ro_reach_ret_cases c hK hFc he hr with
      ⟨T', hσ, -, -, -, -⟩ | ⟨D₂, T₂, q₂, hsub, hK₂, hF₂, hrc, hr₂⟩
    · exfalso
      have hσ' : σf = Cfg.one T' t (Tree.ret e) p o := hσ
      rw [hσ'] at hemp
      have : t ∈ (∅ : Finset 𝔸) := by
        rw [← hemp]
        exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _)
      exact Finset.notMem_empty _ this
    · obtain ⟨-, Df', hr'⟩ := (h.proof_ro_poolLe_done hW hE hsem (hD.trans hsub) hK₂ hF₂).ends σf q'
        ⟨hemp, Df, hr₂⟩
      exact ⟨hemp, Df', hrc.trans hr'⟩
  · -- the states of `E` that a run comes to
    rintro q' ⟨D', σ', hr⟩
    rcases proof_ro_reach_ret_cases c hK hFc he hr with
      ⟨T', -, -, -, -, hrc⟩ | ⟨D₂, T₂, q₂, hsub, hK₂, hF₂, hrc, hr₂⟩
    · exact ⟨_, _, hrc⟩
    · obtain ⟨D'', σ'', hr'⟩ := (h.proof_ro_poolLe_done hW hE hsem (hD.trans hsub) hK₂ hF₂).covers q'
        ⟨D', σ', hr₂⟩
      exact ⟨D'', σ'', hrc.trans hr'⟩
  · -- the divergences: before its step the pool of `ret e` does not diverge
    rintro q' ⟨D', σ', hr, hd⟩
    rcases proof_ro_reach_ret_cases c hK hFc he hr with
      ⟨T', hσ, -, -, -, -⟩ | ⟨D₂, T₂, q₂, hsub, hK₂, hF₂, hrc, hr₂⟩
    · exact (not_div_ret (Or.inl hσ) hd).elim
    · obtain ⟨D'', σ'', hr', hd'⟩ :=
        (h.proof_ro_poolLe_done hW hE hsem (hD.trans hsub) hK₂ hF₂).divAt q' ⟨D', σ', hr₂, hd⟩
      exact ⟨D'', σ'', hrc.trans hr', hd'⟩
  · -- the infinite runs
    intro hinf
    refine ⟨fun v => (sys M sem E).Inf v ∨ ∃ (D' : Finset 𝔸) (T' : Tbl 𝔸 W Fml) (q' : E.Q),
      v = (D', Cfg.one T' t c p o, q') ∧ D₁ ⊆ D' ∧ Start E D' T' t p o q' ∧
      Fits sem (Cfg.one T' t c p o) (E.part q') ∧
      (sys M sem E).Inf (D', Cfg.one T' t (Tree.ret e) p o, q'),
      Or.inr ⟨D₁, T, q, rfl, Finset.Subset.refl _, hK, hFc, hinf⟩, ?_⟩
    have hleft : ∀ v, (sys M sem E).Inf v → ∃ s₁ s₂, (sys M sem E).Reach v s₁ ∧
        (sys M sem E).move s₁ true s₂ ∧ ((sys M sem E).Inf s₂ ∨
          ∃ (D' : Finset 𝔸) (T' : Tbl 𝔸 W Fml) (q' : E.Q),
            s₂ = (D', Cfg.one T' t c p o, q') ∧ D₁ ⊆ D' ∧ Start E D' T' t p o q' ∧
            Fits sem (Cfg.one T' t c p o) (E.part q') ∧
            (sys M sem E).Inf (D', Cfg.one T' t (Tree.ret e) p o, q')) := by
      intro v hv
      obtain ⟨s₁, s₂, hr, hm, hi⟩ := hv.unfold
      exact ⟨s₁, s₂, hr, hm, Or.inl hi⟩
    rintro v (hv | ⟨D', T', q', rfl, hsub', hK', hF', hi⟩)
    · exact hleft v hv
    · obtain ⟨s₁, s₂, hr, hm, hi'⟩ := hi.unfold
      rcases proof_ro_reach_ret_cases c hK' hF' (he.mono (Finset.coe_subset.2 hsub')) hr with
        ⟨T'', hσ, hsub'', hK'', hF'', hrc⟩ | ⟨D₂, T₂, q₂, hsub₂, hK₂, hF₂, hrc, hr₂⟩
      · obtain ⟨D₃, σ₃, q₃⟩ := s₁
        obtain rfl : σ₃ = Cfg.one T'' t (Tree.ret e) p o := hσ
        obtain ⟨Du, σu, qu⟩ := s₂
        obtain ⟨T₃, hσu, hsub₃, hF₃, hm'⟩ := proof_ro_emove_one hm c
        obtain rfl : σu = Cfg.one T₃ t (Tree.ret e) p o := hσu
        have hKu : Known E Du (Cfg.one T₃ t (Tree.ret e) p o) qu :=
          Known.move (s := (D₃, Cfg.one T'' t (Tree.ret e) p o, q₃))
            (hK''.known (he.mono (Finset.coe_subset.2 (hsub'.trans hsub'')))) hm
        exact ⟨_, _, hrc, hm', Or.inr ⟨Du, T₃, qu, rfl, (hsub'.trans hsub'').trans hsub₃,
          hKu.start, hF₃, hi'⟩⟩
      · have hi₂ : (sys M sem E).Inf
            (D₂, ((Cfg.one T₂ t (Tree.ret e) p o).dropThr t).putOut t e p, q₂) :=
          Sys.Inf.of_reach hr₂ (Sys.Inf.of_move hm hi')
        exact hleft _ (Sys.Inf.of_reach hrc
          ((h.proof_ro_poolLe_done hW hE hsem (hD.trans (hsub'.trans hsub₂)) hK₂ hF₂).infs hi₂))

end RetConv

section BotConv

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_ro_reach_bot_one [MulAction (FinPerm 𝔸) E.Q] (c : Tree (thrSigF 𝔸 Fml S).R X)
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D₁, Cfg.one T t ⊥ p o, q) u') :
    ∃ T' : Tbl 𝔸 W Fml, u'.2.1 = Cfg.one T' t ⊥ p o ∧ D₁ ⊆ u'.1 ∧
      Start E u'.1 T' t p o u'.2.2 ∧ Fits sem (Cfg.one T' t c p o) (E.part u'.2.2) ∧
      (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (u'.1, Cfg.one T' t c p o, u'.2.2) := by
  induction hr with
  | refl => exact ⟨T, rfl, Finset.Subset.refl _, hK, hF, Sys.Reach.refl _⟩
  | @tail b u' _ htr ih =>
    obtain ⟨T', hb, hsub, hK', hF', hrc⟩ := ih
    obtain ⟨Db, σb, qb⟩ := b
    obtain rfl : σb = Cfg.one T' t ⊥ p o := hb
    have hKb : Known E Db (Cfg.one T' t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o) qb :=
      hK'.known fun π _ => Tree.smul_bot π
    rcases htr with hs | ⟨acc, hm⟩
    · exfalso
      have hs' : EStep M sem E.part (Db, Cfg.one T' t ⊥ p o, qb) u' := hs
      cases hs' with
      | @mk _ _ σ₂ _ s B N z hFz hst hd =>
        have hmem : s ∈ ({t} : Finset 𝔸) := hst.mem_pool
        obtain rfl := Finset.mem_singleton.1 hmem
        exact hst.not_bot (FMap.val_single_self _ _)
    · obtain ⟨T'', hσ, hsub', hF'', hm'⟩ := proof_ro_emove_one hm c
      have hKu := hKb.move hm
      rw [hσ] at hKu
      exact ⟨T'', hσ, hsub.trans hsub', hKu.start, hF'', hrc.trans (Sys.Reach.move hm')⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_ro_one_dom_ne {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {o : Option Fml} :
    (Cfg.one T t c p o).pool.dom ≠ ∅ := fun h =>
  Finset.notMem_empty t (h ▸ FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))

theorem LeRet.proof_ro_div_of_le_bot (h : LeRet M sem D c ⊥ p) [MulAction (FinPerm 𝔸) E.Q]
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    (sys M sem E).Div (D₁, Cfg.one T t c p o, q) := by
  refine proof_ro_noMv_div ?_
  by_contra hnd
  obtain ⟨⟨D', σ', q'⟩, hsr, hnb, hns⟩ := rest_of_not_div hnd
  have hr : (sys M sem E.noMv).Reach (D₁, Cfg.one T t c p o, q) (D', σ', q') := hsr.reach
  have hdead : (sys M sem E.noMv).Dead (D', σ', q') := by
    refine ⟨hnb, ?_⟩
    rintro s' (hs | ⟨acc, hm⟩)
    · exact hns s' hs
    · cases hm with
      | mk _ hmE _ _ _ => exact hmE
  by_cases he : σ'.pool.dom = ∅
  · obtain ⟨-, D'', hr'⟩ := h.shows.ends E.noMv D₁ q t T o hD hK.proof_ro_noMv (stopOk_empty o) hF σ' q'
      ⟨he, D', hr⟩
    obtain ⟨T', hσ, -⟩ := proof_ro_reach_bot_one c hK.proof_ro_noMv hF hr'
    have hσ' : σ' = Cfg.one T' t ⊥ p o := hσ
    rw [hσ'] at he
    exact proof_ro_one_dom_ne he
  · exact not_stuckAt_bot
      (h.stuck E.noMv D₁ q t T o hD hK.proof_ro_noMv (stopOk_empty o) hF q' ⟨D', σ', hr, he, hdead⟩)

theorem LeRet.proof_ro_bot_conv (h : LeRet M sem D c ⊥ p) : LeRet M sem D ⊥ c p := by
  refine ⟨h.valid', h.valid, showsLeS_iff.2 fun E _ D₁ q t T o hD hK _ hF => ?_,
    fun E _ D₁ q t T o _ _ _ _ q' hs => (not_stuckAt_bot hs).elim⟩
  have hFc : Fits sem (Cfg.one T t c p o) (E.part q) := fits_one_iff.1 hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σf q' ⟨hemp, Df, hr⟩
    obtain ⟨T', hσ, -⟩ := proof_ro_reach_bot_one c hK hFc hr
    have hσ' : σf = Cfg.one T' t ⊥ p o := hσ
    rw [hσ'] at hemp
    exact (proof_ro_one_dom_ne hemp).elim
  · rintro q' ⟨D', σ', hr⟩
    obtain ⟨T', -, -, -, -, hrc⟩ := proof_ro_reach_bot_one c hK hFc hr
    exact ⟨_, _, hrc⟩
  · rintro q' ⟨D', σ', hr, -⟩
    obtain ⟨T', -, hsub, hK', hF', hrc⟩ := proof_ro_reach_bot_one c hK hFc hr
    exact ⟨_, _, hrc, h.proof_ro_div_of_le_bot (hD.trans hsub) hK' hF'⟩
  · intro hinf
    refine Sys.inf_of (U := sys M sem E) (V := sys M sem E)
      (R := fun u v => ∃ (D' : Finset 𝔸) (T' : Tbl 𝔸 W Fml) (q' : E.Q),
        u = (D', Cfg.one T' t ⊥ p o, q') ∧ v = (D', Cfg.one T' t c p o, q') ∧
        Start E D' T' t p o q' ∧ Fits sem (Cfg.one T' t c p o) (E.part q')) ?_ ?_
      ⟨D₁, T, q, rfl, rfl, hK, hFc⟩ hinf
    · rintro _ _ u' ⟨D', T', q', rfl, rfl, hK', hF'⟩ hr
      obtain ⟨T'', hσ, -, hK'', hF'', hrc⟩ := proof_ro_reach_bot_one c hK' hF' hr
      obtain ⟨Du, σu, qu⟩ := u'
      obtain rfl : σu = Cfg.one T'' t ⊥ p o := hσ
      exact ⟨_, hrc, Du, T'', qu, rfl, rfl, hK'', hF''⟩
    · rintro _ _ u' ⟨D', T', q', rfl, rfl, hK', hF'⟩ hm
      obtain ⟨T'', hσ, -, hF'', hm'⟩ := proof_ro_emove_one hm c
      obtain ⟨Du, σu, qu⟩ := u'
      obtain rfl : σu = Cfg.one T'' t ⊥ p o := hσ
      have hKu : Known E Du (Cfg.one T'' t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o) qu :=
        Known.move (s := (D', Cfg.one T' t ⊥ p o, q'))
          (hK'.known fun π _ => Tree.smul_bot π) hm
      exact ⟨_, _, Sys.Reach.refl _, hm', Du, T'', qu, rfl, rfl, hKu.start, hF''⟩

end BotConv

theorem RoR.proof_ro_equiv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : RoR M sem D c p) :
    (∃ e : X, EquivRet M sem D c (Tree.ret e) p) ∨ EquivRet M sem D c ⊥ p := by
  rcases h with ⟨e, he⟩ | hb
  · exact Or.inl ⟨e, he, he.proof_ro_ret_conv hW hE hsem⟩
  · exact Or.inr ⟨hb, hb.proof_ro_bot_conv⟩

theorem RoR.proof_ro_of_equiv {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : (∃ e : X, EquivRet M sem D c (Tree.ret e) p) ∨ EquivRet M sem D c ⊥ p) :
    RoR M sem D c p :=
  h.elim (fun ⟨e, he⟩ => Or.inl ⟨e, he.1⟩) fun hb => Or.inr hb.1

end Pool

end SSA
