module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffREnd.lean
   Revision 4b7f6b5085ac930ff26a10957c82338f8e0799eb. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem proof_rest_of_not_div {St : Type*} {U : Sys St} {s : St} (h : ¬ U.Div s) :
    ∃ s', U.SReach s s' ∧ ¬ U.bot s' ∧ ∀ s'', ¬ U.step s' s'' := by
  by_contra hne
  refine h ⟨fun x => U.SReach s x, Relation.ReflTransGen.refl, fun x hx => ?_⟩
  by_cases hb : U.bot x
  · exact Or.inl hb
  · by_contra hns
    exact hne ⟨x, hx, hb, fun x' hx' => hns (Or.inr ⟨x', hx', hx.tail hx'⟩)⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Env.proof_quiet_no_move (q : (Env.quiet 𝔸 W Fml X).Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml X)
    (acc : Bool) (q' : (Env.quiet 𝔸 W Fml X).Q) : ¬ (Env.quiet 𝔸 W Fml X).move q B N l acc q' :=
  fun h => h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem Env.proof_quiet_named (G : Finset 𝔸) : (Env.quiet 𝔸 W Fml X).Named G where
  part _ _ _ := rfl
  move _ _ _ _ _ _ _ _ h := h.elim
  known _ _ _ _ _ _ h := h.elim
  made _ _ _ _ _ _ _ _ _ h := h.elim
  fresh _ _ _ _ _ _ h := h.elim

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.proof_of_start {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸}
    {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    HasStart S X sem D p :=
  ⟨E, inferInstance, D₁, q, t, T, o, hD, hK, fits_one_iff.1 hF⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.proof_more (h : HasStart S X sem D p) (s : Finset 𝔸) :
    HasStart S X sem (D ∪ s) p := by
  obtain ⟨E, _, D₁, q, t, T, o, hD₁, hK, hF⟩ := h
  exact ⟨E, inferInstance, D₁ ∪ s, q, t, T, o, Finset.union_subset_union_left hD₁,
    hK.mono Finset.subset_union_left, hF⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.proof_quiet (h : HasStart S X sem D p) :
    ∃ (D₁ : Finset 𝔸) (g : Part 𝔸 W Fml) (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ ∧
      Start (Env.quiet 𝔸 W Fml X) D₁ T t p o g ∧
      ∀ c : Tree (thrSigF 𝔸 Fml S).R X, Fits sem (Cfg.one T t c p o) g := by
  obtain ⟨E, _, D₁, q, t, T, o, hD₁, hK, hF⟩ := h
  exact ⟨D₁, E.part q, t, T, o, hD₁, ⟨Env.proof_quiet_named D₁, hK.id, hK.tbl, hK.part, hK.tok,
    supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)⟩,
    fun _ => fits_one_iff.1 hF⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_fitsAt_one_cast {Y : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R Y} {p g z : Part 𝔸 W Fml}
    {o : Option Fml} (h : FitsAt sem (Cfg.one T t c p o) g z) :
    FitsAt sem (Cfg.one T t c' p o) g z := by
  have hs : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml Y).slots = (Cfg.one T t c p o).slots := rfl
  have hp : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml Y).part g = (Cfg.one T t c p o).part g := by
    funext i
    cases i with
    | thr a =>
      by_cases ha : a = t
      · subst ha
        simp [Cfg.part, Cfg.one]
      · simp [Cfg.part, Cfg.one, FMap.val_single_of_ne ha]
    | _ => rfl
  exact ⟨by rw [hs, hp]; exact h.prod, h.agree, h.good, h.out⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.proof_cast {Y : Type u} [Nominal 𝔸 Y] (h : HasStart S X sem D p) :
    HasStart S Y sem D p := by
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := h.proof_quiet
  obtain ⟨z, hz⟩ := hF ⊥
  exact ⟨Env.quiet 𝔸 W Fml Y, inferInstance, D₁, g, t, T, o, hD,
    ⟨Env.proof_quiet_named D₁, hK.id, hK.tbl, hK.part, hK.tok, hK.state⟩, z, proof_fitsAt_one_cast hz⟩

theorem LeR.proof_of_not_hasStart (h : ¬ HasStart S X sem D p) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') : LeR M sem Sp D c c' p :=
  ⟨⟨hc, fun _ _ _ _ _ _ _ hD hK _ hF => (h (HasStart.proof_of_start hD hK hF)).elim⟩,
    ⟨hc', fun _ _ _ _ _ _ _ hD hK _ hF => (h (HasStart.proof_of_start hD hK hF)).elim⟩,
    ⟨fun _ _ _ _ _ _ _ hD hK _ hF => (h (HasStart.proof_of_start hD hK hF)).elim,
      fun _ _ _ _ _ _ _ hD hK _ hF => (h (HasStart.proof_of_start hD hK hF)).elim,
      fun _ _ _ _ _ _ _ hD hK _ hF => (h (HasStart.proof_of_start hD hK hF)).elim,
      fun _ _ _ _ _ _ _ hD hK _ hF => (h (HasStart.proof_of_start hD hK hF)).elim⟩,
    fun _ _ _ _ _ _ _ hD hK _ hF => (h (HasStart.proof_of_start hD hK hF)).elim⟩

theorem RoR.proof_of_not_hasStart (h : ¬ HasStart S X sem D p) (hc : Supports (↑D : Set 𝔸) c) :
    RoR M sem D c p :=
  Or.inr (LeR.proof_of_not_hasStart h hc fun π _ => Tree.smul_bot π)

section Ret

variable {E : Env 𝔸 W Fml X} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_one_done_pool :
    (((Cfg.one T t (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p o).dropThr t).putOut t x
      p).pool.dom = ∅ := by
  show ((FMap.single t (Tree.ret x, p)).erase t).dom = ∅
  rw [FMap.dom_erase, FMap.dom_single, Finset.erase_singleton]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_one_done_out :
    (((Cfg.one T t (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p o).dropThr t).putOut t x
      p).out.val t = some (x, p) :=
  FMap.val_insert_self _ _ _

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_reach_ret_quiet (hmv : ∀ q B N l acc q', ¬ E.move q B N l acc q')
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (h0 : u.2.1 = Cfg.one T t (Tree.ret x) p o ∨
      u.2.1 = ((Cfg.one T t (Tree.ret x) p o).dropThr t).putOut t x p) :
    (u'.2.1 = Cfg.one T t (Tree.ret x) p o ∨
      u'.2.1 = ((Cfg.one T t (Tree.ret x) p o).dropThr t).putOut t x p) ∧ u'.2.2 = u.2.2 := by
  induction hr with
  | refl => exact ⟨h0, rfl⟩
  | tail _ htr ih =>
    obtain ⟨ih, ihq⟩ := ih
    rcases htr with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk _ σ₁ σ₂ _ s B N z hF hst hd =>
        refine ⟨?_, ihq⟩
        rcases ih with e | e
        · have e' : σ₁ = Cfg.one T t (Tree.ret x) p o := e
          subst e'
          have hmem : s ∈ ({t} : Finset 𝔸) := hst.mem_pool
          obtain rfl := Finset.mem_singleton.1 hmem
          obtain ⟨-, -, rfl⟩ := hst.ret_inv (FMap.val_single_self _ _)
          exact Or.inr rfl
        · have e' : σ₁ = ((Cfg.one T t (Tree.ret x) p o).dropThr t).putOut t x p := e
          subst e'
          have hmem := hst.mem_pool
          rw [proof_one_done_pool] at hmem
          exact absurd hmem (Finset.notMem_empty _)
    · cases hm with
      | mk _ hmE _ _ _ => exact (hmv _ _ _ _ _ _ hmE).elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_not_div_ret {D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h0 : σ = Cfg.one T t (Tree.ret x) p o ∨
      σ = ((Cfg.one T t (Tree.ret x) p o).dropThr t).putOut t x p) :
    ¬ (sys M sem E).Div (D₁, σ, q) := by
  have hdone : ∀ D₂ : Finset 𝔸, ¬ (sys M sem E).Div
      (D₂, ((Cfg.one T t (Tree.ret x) p o).dropThr t).putOut t x p, q) := by
    intro D₂ hd
    rcases hd.unfold with ⟨s, p', hs⟩ | ⟨s', hs, -⟩
    · have := FMap.mem_dom_of_eq_some hs
      rw [proof_one_done_pool] at this
      exact Finset.notMem_empty _ this
    · cases hs with
      | mk _ hst _ =>
        have hmem := hst.mem_pool
        rw [proof_one_done_pool] at hmem
        exact Finset.notMem_empty _ hmem
  rcases h0 with rfl | rfl
  · intro hd
    rcases hd.unfold with ⟨s, p', hs⟩ | ⟨s', hs, hd'⟩
    · have hs' : (FMap.single t ((Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X), p)).val s =
          some (⊥, p') := hs
      by_cases hst : s = t
      · subst hst
        rw [FMap.val_single_self] at hs'
        exact Tree.bot_ne_ret _ (Prod.mk.inj (Option.some.inj hs')).1.symm
      · rw [FMap.val_single_of_ne hst] at hs'
        cases hs'
    · cases hs with
      | @mk _ _ σ₂ _ s B N z hF hst hd =>
        have hmem : s ∈ ({t} : Finset 𝔸) := hst.mem_pool
        obtain rfl := Finset.mem_singleton.1 hmem
        obtain ⟨-, -, rfl⟩ := hst.ret_inv (FMap.val_single_self _ _)
        exact hdone _ hd'
  · exact hdone _

end Ret

namespace LeRet

variable {e e' : X}

theorem proof_exists_end (h : LeRet M sem D c (Tree.ret e) p) {E : Env 𝔸 W Fml X}
    [MulAction (FinPerm 𝔸) E.Q] (hmv : ∀ q B N l acc q', ¬ E.move q B N l acc q')
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    Ends M sem E D₁ (Cfg.one T t c p o) q
      (((Cfg.one T t (Tree.ret e) p o).dropThr t).putOut t e p) q := by
  have hF' : Fits sem (Cfg.one T t (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R X) p o) (E.part q) :=
    fits_one_iff.1 hF
  have hnd : ¬ (sys M sem E).Div (D₁, Cfg.one T t c p o, q) := by
    intro hd
    obtain ⟨D', σ', hr, hd'⟩ := h.shows.divAt E D₁ q t T o hD hK (stopOk_empty o) hF q
      ⟨D₁, _, Sys.Reach.refl _, hd⟩
    exact proof_not_div_ret (proof_reach_ret_quiet hmv hr (Or.inl rfl)).1 hd'
  obtain ⟨⟨D', σ', q'⟩, hsr, hnb, hns⟩ := proof_rest_of_not_div hnd
  have hr : (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (D', σ', q') := hsr.reach
  have hdead : (sys M sem E).Dead (D', σ', q') := by
    refine ⟨hnb, ?_⟩
    rintro s' (hs | ⟨acc, hm⟩)
    · exact hns s' hs
    · cases hm with
      | mk _ hmE _ _ _ => exact hmv _ _ _ _ _ _ hmE
  have he : σ'.pool.dom = ∅ := by
    by_contra hne
    exact not_stuckAt_ret' hF'
      (h.stuck E D₁ q t T o hD hK (stopOk_empty o) hF q' ⟨D', σ', hr, hne, hdead⟩)
  obtain ⟨-, D'', hr'⟩ := h.shows.ends E D₁ q t T o hD hK (stopOk_empty o) hF σ' q'
    ⟨he, D', hr⟩
  obtain ⟨hσ, hq⟩ := proof_reach_ret_quiet hmv hr' (Or.inl rfl)
  obtain rfl : q' = q := hq
  rcases hσ with hσ | hσ
  · exfalso
    have hσ' : σ' = Cfg.one T t (Tree.ret e) p o := hσ
    rw [hσ'] at he
    have : t ∈ (∅ : Finset 𝔸) := by
      rw [← he]
      exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _)
    exact Finset.notMem_empty _ this
  · have hσ' : σ' = ((Cfg.one T t (Tree.ret e) p o).dropThr t).putOut t e p := hσ
    subst hσ'
    exact ⟨he, D', hr⟩

theorem proof_ret_unique (hs : HasStart S X sem D p) (h : LeRet M sem D c (Tree.ret e) p)
    (h' : LeRet M sem D c (Tree.ret e') p) : e = e' := by
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := hs.proof_quiet
  have hend := h.proof_exists_end Env.proof_quiet_no_move hD hK (hF c)
  obtain ⟨-, D'', hr'⟩ := h'.shows.ends (Env.quiet 𝔸 W Fml X) D₁ g t T o hD hK (stopOk_empty o) (hF c) _ _ hend
  obtain ⟨hσ, -⟩ := proof_reach_ret_quiet Env.proof_quiet_no_move hr' (Or.inl rfl)
  rcases hσ with hσ | hσ
  · exfalso
    have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.pool.dom) hσ
    simp only [proof_one_done_pool] at h1
    have : t ∈ (∅ : Finset 𝔸) := by
      rw [h1]
      exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _)
    exact Finset.notMem_empty _ this
  · have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.out.val t) hσ
    simp only [proof_one_done_out] at h1
    exact (Prod.mk.inj (Option.some.inj h1)).1

theorem proof_not_bot (hs : HasStart S X sem D p) (h : LeRet M sem D c (Tree.ret e) p)
    (h0 : LeRet M sem D c ⊥ p) : False := by
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := hs.proof_quiet
  have hend := h.proof_exists_end Env.proof_quiet_no_move hD hK (hF c)
  obtain ⟨-, D'', hr'⟩ := h0.shows.ends (Env.quiet 𝔸 W Fml X) D₁ g t T o hD hK (stopOk_empty o) (hF c) _ _ hend
  have hb := reach_keeps_bot (t := t) (p := p) hr' (FMap.val_single_self _ _)
  have := FMap.mem_dom_of_eq_some hb
  dsimp only at this
  rw [proof_one_done_pool] at this
  exact Finset.notMem_empty _ this

theorem proof_mem_post (hs : HasStart S X sem D p) (h : LeRet M sem D c (Tree.ret e) p)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) : ∃ D', D ⊆ D' ∧ (e, p) ∈ Post D' := by
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := hs.proof_quiet
  obtain ⟨-, D', hr⟩ := h.proof_exists_end Env.proof_quiet_no_move hD hK (hF c)
  exact ⟨D', hD.trans (reach_names hr),
    ((hv.runs (Env.quiet 𝔸 W Fml X) D₁ g t T o hD hK (stopOk_empty o) (hF c) D' _ _ hr).out t e p proof_one_done_out).2⟩

theorem proof_supp_ret (h : LeRet M sem D c (Tree.ret e) p) : supp e ⊆ D :=
  supp_subset (Tree.supports_ret_iff.1 h.valid'.sup)

end LeRet

theorem Cfg.proof_smul_one (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml) :
    π • (Cfg.one T t c p o : Cfg 𝔸 S W Fml X) = Cfg.one (π • T) (π t) (π • c) (π • p) (π • o) := by
  have ht : π • tokOne t o = tokOne (π t) (π • o) := by
    cases o with
    | none => exact FMap.smul_empty π
    | some Q => exact FMap.smul_single π t Q
  show (⟨π • T, π • FMap.single t (c, p), π • tokOne t o, π • FMap.empty, π • emp⟩ :
    Cfg 𝔸 S W Fml X) = _
  rw [FMap.smul_single, ht, FMap.smul_empty, NomSepAlg.smul_emp]
  rfl

theorem LeRet.proof_supp_ret_of_forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} {e : X} (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : HasStart S X sem D p) (h : LeRet M sem (D ∪ s) c (Tree.ret e) p) : supp e ⊆ D := by
  intro a ha
  by_contra haD
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := (hs.proof_more s).proof_quiet
  obtain ⟨hemp, D', hr⟩ := h.proof_exists_end Env.proof_quiet_no_move hD hK (hF c)
  have hD₁D' : D₁ ⊆ D' := reach_names hr
  have haD₁ : a ∈ D₁ := hD (h.proof_supp_ret ha)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset D'
  have hbD₁ : b ∉ D₁ := fun h' => hb (hD₁D' h')
  have hπD : ∀ x ∈ D, FinPerm.swap a b x = x := fun x hx =>
    FinPerm.swap_apply_of_ne_of_ne (by rintro rfl; exact haD hx)
      (by rintro rfl; exact hbD₁ (hD (Finset.mem_union_left _ hx)))
  generalize hπ : FinPerm.swap a b = π at hπD
  have hπa : π a = b := by rw [← hπ]; exact FinPerm.swap_apply_left a b
  have hπc : π • c = c := hc π fun x hx => hπD x (Finset.mem_coe.1 hx)
  have hπp : π • p = p := smul_eq_of_fixes_supp fun x hx => hπD x (hp hx)
  -- the run, renamed
  have hK₀ : Known (Env.quiet 𝔸 W Fml X) D₁ (Cfg.one T t c p o) g :=
    hK.known (hc.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans hD)))
  obtain ⟨_, hr₁, rfl⟩ := (sys_smul (M := M) hE hsem (Env.proof_quiet_named (X := X) ∅) (π := π)
    (fun _ h => absurd h (Finset.notMem_empty _))).reach (R := fun u v => v = stSmul π u) rfl hr
  have hone : π • (Cfg.one T t c p o : Cfg 𝔸 S W Fml X) = Cfg.one (π • T) (π t) c p (π • o) := by
    rw [Cfg.proof_smul_one, hπc, hπp]
  have hK₁ : Known (Env.quiet 𝔸 W Fml X) (D₁.map π.toEmbedding)
      (Cfg.one (π • T) (π t) c p (π • o)) (π • g) := by
    rw [← hone]
    exact ⟨Env.proof_quiet_named _, supports_map_smul π hK₀.pool, supports_map_smul π hK₀.state⟩
  have hDπ : D ⊆ D₁.map π.toEmbedding := fun x hx => FinPerm.mem_map.2 (by
    rw [FinPerm.inv_apply_of_fixes (hπD x hx)]
    exact hD (Finset.mem_union_left _ hx))
  have hr₁' : (sys M sem (Env.quiet 𝔸 W Fml X)).Reach
      (D₁.map π.toEmbedding, Cfg.one (π • T) (π t) c p (π • o), π • g)
      (D'.map π.toEmbedding,
        π • ((Cfg.one T t (Tree.ret e) p o).dropThr t).putOut t e p, π • g) := by
    rw [← hone]
    exact hr₁
  -- with `s` known besides
  have hR₀ : MoreRel (Env.quiet 𝔸 W Fml X) (D₁.map π.toEmbedding) s
      (D₁.map π.toEmbedding, Cfg.one (π • T) (π t) c p (π • o), π • g)
      (D₁.map π.toEmbedding ∪ s, Cfg.one (π • T) (π t) c p (π • o), π • g) := by
    refine ⟨Finset.Subset.refl _, hK₁, 1, fun _ _ => rfl, ?_⟩
    show _ = ((D₁.map π.toEmbedding).map (1 : FinPerm 𝔸).toEmbedding ∪ s, (1 : FinPerm 𝔸) • _,
      (1 : FinPerm 𝔸) • _)
    rw [FinPerm.map_eq_of_fixes (π := 1) fun _ _ => rfl, one_smul, one_smul]
  obtain ⟨v', hr₂, -, -, ρ, hρ, rfl⟩ := (more_sim (M := M) hW hE hsem
    (Env.proof_quiet_named (X := X) (D₁.map π.toEmbedding)) s).reach hR₀ hr₁'
  -- the end of the run is an end of `ret e`
  have hSt : Start (Env.quiet 𝔸 W Fml X) (D₁.map π.toEmbedding ∪ s) (π • T) (π t) p (π • o)
      (π • g) := hK₁.start.mono Finset.subset_union_left
  have hFit : Fits sem (Cfg.one (π • T) (π t) c p (π • o)) (π • g) := by
    rw [← hone]
    exact (hF c).smul hsem π
  have hpool : (ρ • π • ((Cfg.one T t (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R X) p o).dropThr
      t).putOut t e p).pool.dom = ∅ := by
    rw [Cfg.smul_pool, FMap.smul_dom, Cfg.smul_pool, FMap.smul_dom, hemp, Finset.map_empty,
      Finset.map_empty]
  obtain ⟨-, D'', hr₃⟩ := h.shows.ends (Env.quiet 𝔸 W Fml X) _ (π • g) (π t) (π • T) (π • o)
    (Finset.union_subset_union_left hDπ) hSt (stopOk_empty _) hFit _ _ ⟨hpool, _, hr₂⟩
  obtain ⟨hσ, -⟩ := proof_reach_ret_quiet Env.proof_quiet_no_move hr₃ (Or.inl rfl)
  have hρt : ρ⁻¹ (π t) = π t := FinPerm.inv_apply_of_fixes (hρ (π t) (FinPerm.mem_map.2 (by
    rw [FinPerm.inv_apply_self]
    exact hK.id)))
  have he : ρ • π • e = e := by
    rcases hσ with hσ | hσ
    · exfalso
      have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.pool.dom) hσ
      simp only [hpool] at h1
      have : π t ∈ (∅ : Finset 𝔸) := by
        rw [h1]
        exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _)
      exact Finset.notMem_empty _ this
    · have h1 := congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.out.val (π t)) hσ
      simp only [Cfg.smul_out, FMap.smul_val, hρt, FinPerm.inv_apply_self, proof_one_done_out,
        Option.map_some] at h1
      exact (Prod.mk.inj (Option.some.inj h1)).1
  -- so `b` is a name of `e`
  have hbe : b ∈ supp e := by
    have h1 : π a ∈ supp (π • e) := by
      rw [← map_supp]
      exact FinPerm.mem_map.2 (by rw [FinPerm.inv_apply_self]; exact ha)
    have h2 : ρ (π a) ∈ supp (ρ • π • e) := by
      rw [← map_supp]
      exact FinPerm.mem_map.2 (by rw [FinPerm.inv_apply_self]; exact h1)
    rw [he, hπa, hρ b (FinPerm.mem_map.2 (by
      rw [← hπa, FinPerm.inv_apply_self]
      exact haD₁))] at h2
    exact h2
  exact hbD₁ (hD (h.proof_supp_ret hbe))

theorem RoR.proof_forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hp : supp p ⊆ D) (h : RoR M sem (D ∪ s) c p) : RoR M sem D c p := by
  by_cases hs : HasStart S X sem D p
  · rcases h with ⟨e, he⟩ | h0
    · have hes : Supports (↑D : Set 𝔸) (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R X) :=
        Machine.ret_supported (LeRet.proof_supp_ret_of_forget hW hE hsem hv.sup hp hs he)
      exact Or.inl ⟨e, LeR.forget hW hE hsem hv
        (ValidRuns.forget_const hW hE hsem hes (fun π _ => Set.smul_set_univ)
          (fun π _ => Set.smul_set_empty) he.valid') he⟩
    · exact Or.inr (LeR.forget hW hE hsem hv
        (ValidRuns.forget_const hW hE hsem (fun π _ => Tree.smul_bot π)
          (fun π _ => Set.smul_set_univ) (fun π _ => Set.smul_set_empty) h0.valid') h0)
  · exact RoR.proof_of_not_hasStart hs hv.sup

end Pool

end SSA
