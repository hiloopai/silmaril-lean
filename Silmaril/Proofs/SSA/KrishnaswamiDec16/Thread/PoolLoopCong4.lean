module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong4.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong4.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y Z : Type u}

theorem Cfg.proof_setThr_oneD16 (T : Tbl 𝔸 W Fml) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o).setThr t c' p = Cfg.one T t c' p o := by
  have e₁ : (FMap.single t (c, p)).insert t (c', p) = FMap.single t (c', p) :=
    FMap.ext_val (funext fun a => by
      by_cases ha : a = t
      · subst ha
        simp
      · simp [ha])
  simp [Cfg.one, Cfg.setThr, e₁]

theorem Cfg.proof_one_idsD16 {D : Finset 𝔸} (T : Tbl 𝔸 W Fml) {t : 𝔸} (ht : t ∈ D)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o).pool.dom ∪ (Cfg.one T t c p o).out.dom ⊆ D := by
  intro a ha
  simp only [Cfg.one, FMap.dom_single, FMap.dom_empty, Finset.union_empty,
    Finset.mem_singleton] at ha
  exact ha ▸ ht

theorem Cfg.proof_one_outD16 (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) : (Cfg.one T t c p o).out.dom = ∅ := rfl

theorem proof_prel_singleD16 {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Z → Prop}
    {Rx : X → Z → Prop} (T : Tbl 𝔸 W Fml) (t : 𝔸) (p : Part 𝔸 W Fml) (o : Option Fml)
    {w : Tree (thrSigF 𝔸 Fml S).R X} {w' : Tree (thrSigF 𝔸 Fml S).R Z} (h : Rt w w') :
    PRel Rt Rx (Cfg.one T t w p o) (Cfg.one T t w' p o) :=
  ⟨rfl, rfl, MRel.single t ⟨h, rfl⟩, MRel.empty, rfl⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Cfg.proof_sans_idsD16 (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    (σ.sansD16 t).pool.dom ∪ (σ.sansD16 t).out.dom ⊆ σ.pool.dom ∪ σ.out.dom := by
  intro a ha
  simp only [Cfg.sansD16, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase, Finset.mem_union,
    Finset.mem_erase] at ha ⊢
  tauto

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
theorem proof_supports_ret_selfD16 {s : Set 𝔸} {x : X} (h : Supports s x) :
    Supports s (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
  fun π hπ => by rw [Tree.smul_ret, h π hπ]

theorem proof_goodQ_oneD16 {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {w : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml} {o : Option Fml}
    (hF : Fits sem (Cfg.one T t w p o) g) (hs : M.SafeDRev sem Q (fun _ => ∅) D w p) :
    GoodQRev M sem (only t Q) D (Cfg.one T t w p o) g := by
  refine ⟨hF, fun s c₁ p₁ hs' => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (Cfg.one T s w p o : Cfg 𝔸 S W Fml X).pool.val s = some (w, p) from
      FMap.val_single_self _ _] at hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
    exact hs.conseq (fun _ _ he => ⟨rfl, he⟩) (fun _ _ he => he.elim)
  · rw [show (Cfg.one T t w p o : Cfg 𝔸 S W Fml X).pool.val s = none from
      FMap.val_single_of_ne hst _] at hs'
    cases hs'

theorem proof_kept_oneD16 {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {w : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml} {o : Option Fml}
    (hF : Fits sem (Cfg.one T t w p o) g) (hs : M.SafeDRev sem Q (fun _ => ∅) D w p) :
    KeptRev M sem t Q D (Cfg.one T t w p o) g :=
  ⟨proof_goodQ_oneD16 hF hs, fun s z p' ho => by
    have hs : s ∈ (Cfg.one T t w p o).out.dom := FMap.mem_dom_of_eq_some ho
    rw [Cfg.proof_one_outD16] at hs
    exact absurd hs (Finset.notMem_empty _)⟩

theorem Cfg.proof_ids_of_supportsD16 {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (h : Supports (↑s : Set 𝔸) σ) : σ.pool.dom ∪ σ.out.dom ⊆ s :=
  Finset.union_subset (FMap.dom_subset_of_supports (Cfg.supports_iff.1 h).2.1)
    (FMap.dom_subset_of_supports (Cfg.supports_iff.1 h).2.2.1)

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem BRel.proof_subD16 {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : BRel sem E d v u) : u.1 ⊆ v.1 := by
  obtain ⟨D₁, σ₁, x⟩ := v
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨τ₁, ρ₁, -, -, hJ, -⟩ := h
  have hJ' : JRel sem E (D, σ, q) (D₁, ρ₁, x) := hJ
  cases hJ' with
  | mk _ _ _ hsub _ => exact hsub

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem PoolLe.proof_xleD16 {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : PoolLe M sem E D σ σ' q) :
    Sys.XLe (sys M sem E) (sys M sem E) (D, σ, q) (D, σ', q) where
  infs := h.infs
  covers u' hr := by
    obtain ⟨D', σ'', hr'⟩ := h.covers u'.2.2 ⟨u'.1, u'.2.1, hr⟩
    exact ⟨(D', σ'', u'.2.2), hr', rfl⟩
  divAt u' hr hd := by
    obtain ⟨D', σ'', hr', hd'⟩ := h.divAt u'.2.2 ⟨u'.1, u'.2.1, hr, hd⟩
    exact ⟨(D', σ'', u'.2.2), hr', rfl, hd'⟩

end Readings

section Split

variable {E : Env 𝔸 W Fml Y} {σ : Cfg 𝔸 S W Fml Y} {t : 𝔸}
  {c₀ : Tree (thrSigF 𝔸 Fml S).R Y} {p g₁ : Part 𝔸 W Fml} {q : E.Q}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_split_fitsD16 (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    (w : Tree (thrSigF 𝔸 Fml S).R Z) :
    Fits sem (Cfg.one σ.toTbl t w p (σ.tok.val t)) g₁ := by
  obtain ⟨g₁', hside', hfit₁, -⟩ := replace_start ht hfit
  obtain rfl : g₁ = g₁' := hside.func hside'
  exact (proof_prel_singleD16 (Rt := fun (_ : Tree (thrSigF 𝔸 Fml S).R Z)
    (_ : Tree (thrSigF 𝔸 Fml S).R Y) => True) (Rx := fun _ _ => True) σ.toTbl t p
    (σ.tok.val t) (w := w) (w' := c₀) trivial).fits_iff.1 hfit₁

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_split_brelD16 (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) {D D₁ : Finset 𝔸}
    (hD : D ⊆ D₁) (hids : σ.pool.dom ∪ σ.out.dom ⊆ D₁) (w : Tree (thrSigF 𝔸 Fml S).R Z) :
    BRel sem E d (D₁, Cfg.one σ.toTbl t w p (σ.tok.val t), (σ.sansD16 t, g₁, q))
      (D, σ.setThr t (Tree.bind w d) p, q) := by
  obtain ⟨-, -, -, hrest⟩ := replace_start ht hfit
  exact BRel.of_cont (proof_prel_singleD16 _ _ _ _ rfl)
    (JRel.mk (hrest _).1 hside (hrest _).2 hD ((Cfg.proof_sans_idsD16 σ t).trans hids))
    (Cfg.proof_one_idsD16 _ (hids (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some ht))) _ _ _)

omit [Nominal 𝔸 Z] in
theorem proof_split_frelD16 (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) {D : Finset 𝔸}
    (hids : σ.pool.dom ∪ σ.out.dom ⊆ D) (w : Tree (thrSigF 𝔸 Fml S).R Z)
    (hG : GoodRev M sem D (σ.setThr t (Tree.bind w d) p) (E.part q)) :
    FRelRev M sem E d (D, σ.setThr t (Tree.bind w d) p, q)
      (D, Cfg.one σ.toTbl t w p (σ.tok.val t), (σ.sansD16 t, g₁, q)) := by
  obtain ⟨-, -, -, hrest⟩ := replace_start ht hfit
  exact ⟨_, proof_prel_singleD16 _ _ _ _ rfl,
    JRel.mk (hrest _).1 hside (hrest _).2 (Finset.Subset.refl _) ((Cfg.proof_sans_idsD16 σ t).trans hids),
    Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, hG,
    Cfg.proof_one_idsD16 _ (hids (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some ht))) _ _ _⟩

end Split

section Hyp

variable {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C}

theorem LoopHypD16.proof_mono {sd' : Finset 𝔸} (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (h : sd ⊆ sd') : LoopHypD16 M sem JL JR K₀ sd' c c' lam rho where
  hW := H.hW
  hM := H.hM
  hE := H.hE
  hI := H.hI
  hsem := H.hsem
  hJ := H.hJ
  hJ' := H.hJ'
  hcs := H.hcs.mono (Finset.coe_subset.2 h)
  hcs' := H.hcs'.mono (Finset.coe_subset.2 h)
  hlam := H.hlam.mono (Finset.coe_subset.2 h)
  hrho := H.hrho.mono (Finset.coe_subset.2 h)
  hc := fun D a p hD => H.hc D a p (h.trans hD)
  hc' := fun D a p hD => H.hc' D a p (h.trans hD)
  hK := fun π hπ => H.hK π fun a ha => hπ a (h ha)
  hJK := H.hJK
  hN := fun a p hm => (H.hN a p hm).trans
    (Finset.union_subset_union_left (Finset.union_subset_union_left h))
  hKJ := fun D a b p hD => H.hKJ D a b p (h.trans hD)
  hle := fun n D a b p hD => H.hle n D a b p (h.trans hD)

theorem LoopHypD16.proof_goes_smul (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ sd, π a = a) (z : Y ⊕ C) (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u) :
    GoesD16 K₀ c lam (π • z) (π • r) (π • u) := by
  cases z with
  | inl y =>
    have hu : u = Tree.ret y := h
    rw [Sum.smul_inl, hu, Tree.smul_ret]
    exact rfl
  | inr c₀ =>
    obtain ⟨a, rfl, hK, rfl⟩ : ∃ a, lam a = c₀ ∧ (a, r) ∈ K₀ ∧ u = Tree.dagger c a := h
    rw [Sum.smul_inr]
    exact ⟨π • a, (H.hlam π hπ a).symm, H.hK π hπ a r hK, H.hcs.dagger π hπ a⟩

theorem LoopHypD16.proof_goes_supports (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho) (z : Y ⊕ C)
    (r : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u)
    (s : Finset 𝔸) (hs : sd ⊆ s) (hz : supp z ⊆ s) (hr : supp r ⊆ s) :
    Supports (↑s : Set 𝔸) u := by
  have hsup : Supports (↑s : Set 𝔸) z := supports_iff_supp.2 hz
  cases z with
  | inl y =>
    have hu : u = Tree.ret y := h
    rw [hu]
    exact proof_supports_ret_selfD16 fun π hπ => Sum.inl.inj (hsup π hπ)
  | inr c₀ =>
    obtain ⟨a, rfl, hK, rfl⟩ : ∃ a, lam a = c₀ ∧ (a, r) ∈ K₀ ∧ u = Tree.dagger c a := h
    have hc₀ : supp (lam a) ⊆ s := supp_subset fun π hπ => Sum.inr.inj (hsup π hπ)
    have ha : supp a ⊆ s :=
      (H.hN a r hK).trans (Finset.union_subset (Finset.union_subset hs hc₀) hr)
    exact H.hcs.dagger.apply_of hs (supports_iff_supp.2 ha)

end Hyp

theorem proof_loop_prefixD16 (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {Q : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A}
    {r : Part 𝔸 W Fml} {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {t : 𝔸}
    (hthr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r))
    (hgood : GoodQRev M sem (only t Q) D σ₁ x.2.1) (hout : σ₁.out.dom = ∅)
    (hleft : FRelRev M sem E (Tree.go c) (D, σc, qc) (D, σ₁, x))
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r)
    (F : E.Q → Prop) (b : Bool)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c m a) r, (x, b))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelRev M sem E (Tree.go c) u₁ (D₁, τ₁, x₁) := by
  -- the first pool whose thread `t` is the loop that returns on the left
  have hw : Tree.bind (Tree.dagger (Tree.lift c) a) (Tree.go c) =
      Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c) :=
    (Tree.dagger_lift_cont c a).trans (Tree.go_inr c a).symm
  have hRP : FRelRev M sem E (Tree.go c) (D, σc, qc)
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x) :=
    hleft.setPool (fun ρ hρ => hρ.cont_setThr hthr hw)
      (by rw [Cfg.ids_setThr hthr]; exact hleft.ids)
  obtain ⟨⟨D₁, σi, x₁⟩, hv₁, hR₁⟩ := (resume_splitRev hW).reach hRP hr
  have hr₁ : (sys M sem (E.resume M sem (Tree.go c) F)).Reach
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x) (D₁, σi, x₁) :=
    reach_resume_iff.2 hv₁
  -- it has no result on the right: its runs are runs beside the gate
  have hKP : KeptRev M sem t leftPost D (σ₁.setThr t (Tree.dagger (Tree.lift c) a) r) x.2.1 :=
    ⟨hgood.only_setThr hthr (safeD_dagger_liftRev hsafe), fun s z p ho => by
      have hs : s ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some ho
      rw [hout] at hs
      exact absurd hs (Finset.notMem_empty _)⟩
  have hLP : ∀ D₁ D₂ : Finset 𝔸, D₁ ⊆ D₂ →
      (leftPost D₁ : Set ((Y ⊕ A) × Part 𝔸 W Fml)) ⊆ leftPost D₂ := fun _ _ _ _ h => h
  obtain ⟨_, hw₁, -, b₁, rfl⟩ := (gate_of_inv (M := M) (sem := sem)
    (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (I := fun u => KeptRev M sem t leftPost u.1 u.2.1 ((E.resume M sem (Tree.go c) F).part u.2.2))
    (fun u u' h hs => KeptRev.sys_step (E := E.resume M sem (Tree.go c) F) hLP h hs)
    (fun u acc u' h hm => KeptRev.sys_move (E := E.resume M sem (Tree.go c) F) hLP h hm)
    (fun u h s a' r' ho => by
      obtain ⟨-, y, hy⟩ := h.out s _ _ ho
      cases hy)).reach ⟨hKP, b, rfl⟩ hr₁
  -- the pool before the loop
  have hσ₀ : PRel (Bnd (Tree.dagger (Tree.lift c))) InlRel
      ((Cfg.inl σ₁).setThr t (Tree.ret (Sum.inr a)) r)
      (σ₁.setThr t (Tree.dagger (Tree.lift c) a) r) :=
    (prel_inl _ σ₁).setThr t
      (show Bnd _ (Tree.ret (Sum.inr a)) _ from
        (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger (Tree.lift c)))).symm) r
  obtain ⟨n, hn⟩ := cut_reach (c := Tree.lift c) (E := E.loop M sem c F)
    (fun x' : A => (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) hw₁ _ hσ₀
  refine ⟨n, fun m hm => ?_⟩
  have hτ : PRel (CutGE (Tree.lift c)
      (fun x' : A => (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) n) InlRel
      ((Cfg.inl σ₁).setThr t (Tree.ret (Sum.inr a)) r) (σ₁.setThr t (Tree.rounds c m a) r) :=
    ((prel_inl (Tree.cutOff (Tree.lift c)
      (fun x' : A => (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) n) σ₁).mono
      (fun a₀ y h => ⟨n, le_rfl, h⟩) fun _ _ h => h).setThr t
      ⟨m, hm, ((Tree.ret_bind (Sum.inr a) _).trans (Tree.cutOff_lift c m a)).symm⟩ r
  obtain ⟨τ₁, σ₀₁, hrτ, hB₁, hC₁⟩ := hn _ hτ
  refine ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁.setPool (fun ρ hρ => PRel.cont_of_shadow hB₁ hC₁ hρ) ?_⟩
  have h1 : τ₁.pool.dom = σi.pool.dom := hC₁.pool.dom_eq.trans hB₁.pool.dom_eq.symm
  have h2 : τ₁.out.dom = σi.out.dom := hC₁.out.dom_eq.trans hB₁.out.dom_eq.symm
  rw [h1, h2]
  exact hR₁.ids

section BdryD16

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace BdryD16

omit [Nominal 𝔸 C] in
theorem proof_tid (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) : t ∈ D :=
  hB.sub (Cfg.supports_thr hB.known.pool hB.thr).1

omit [Nominal 𝔸 C] in
theorem proof_part (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) : supp p ⊆ D :=
  (Cfg.supports_thr hB.known.pool hB.thr).2.2.trans hB.sub

omit [Nominal 𝔸 C] in
theorem proof_ids (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    σ.pool.dom ∪ σ.out.dom ⊆ D :=
  (Cfg.proof_ids_of_supportsD16 hB.known.pool).trans hB.sub

theorem proof_safeL (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  Machine.SafeDRev.dagger H.hcs H.hc hB.base hB.supL hB.memL

theorem proof_goodL (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    GoodRev M sem D (σ.setThr t (Tree.dagger c a) p) (E.part q) :=
  GoodRev.setThr (hB.good.mono hB.sub) hB.thr (hB.proof_safeL H) (Finset.Subset.refl D) (stopOk_empty _)

omit [Nominal 𝔸 C] in
theorem proof_sup_one (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    {w : Tree (thrSigF 𝔸 Fml S).R Z} (hw : Supports (↑D : Set 𝔸) w) :
    Supports (↑D : Set 𝔸) (Cfg.one σ.toTbl t w p (σ.tok.val t)) := by
  have hpool := (hB.known.mono hB.sub).pool
  exact Cfg.supports_iff.2 ⟨(Cfg.supports_iff.1 hpool).1,
    FMap.supports_single (Finset.mem_coe.2 hB.proof_tid) (supports_pair hw (supports_iff_supp.2 hB.proof_part)),
    FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    supports_tokOne (Finset.mem_coe.2 hB.proof_tid) fun Q hQ =>
      supports_iff_supp.2 (Cfg.supports_tok hpool hQ).2⟩

omit [Nominal 𝔸 C] in
theorem proof_sup_state (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) :
    Supports (↑D : Set 𝔸) ((σ.sansD16 t, g₁, q) : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) := by
  have hK := hB.known.mono hB.sub
  have hσ₂ : Supports (↑D : Set 𝔸) (σ.sansD16 t) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 hB.proof_tid)) (Finset.mem_coe.2 hB.proof_tid))
      Tbl.supports_nil
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  exact supports_pair hσ₂ (supports_pair hg₁ hK.state)

theorem proof_frelL (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) :
    FRelRev M sem E (Tree.go c) (D, σ.setThr t (Tree.dagger c a) p, q)
      (D, Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) := by
  have h := proof_split_frelD16 (M := M) (d := Tree.go c) hB.thr hB.good.fits hside hB.proof_ids
    (Tree.ret (Sum.inr a)) (by rw [Tree.go_inr]; exact hB.proof_goodL H)
  rwa [Tree.go_inr] at h

theorem proof_prefix (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (F : E.Q → Prop)
    (fl : Bool) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, σ.setThr t (Tree.dagger c a) p, q) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach
        (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelRev M sem E (Tree.go c) u₁ (D₁, τ₁, x₁) := by
  have h := proof_loop_prefixD16 (M := M) H.hW (Q := fun D => sumPost Set.univ (JL D))
    (σ₁ := Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t))
    (x := (σ.sansD16 t, g₁, q)) (FMap.val_single_self _ _)
    (proof_goodQ_oneD16 (proof_split_fitsD16 hB.thr hB.good.fits hside _)
      (Machine.safeD_retRev (Machine.supports_ret_inr.2 hB.supL) hB.memL))
    (Cfg.proof_one_outD16 _ _ _ _ _) (hB.proof_frelL H hside) (hB.proof_safeL H) F fl hr
  simpa only [Cfg.proof_setThr_oneD16] using h

theorem proof_keptR (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) :
    KeptRev M sem t (fun D => sumPost Set.univ (JR D)) D
      (Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t)) g₁ :=
  proof_kept_oneD16 (proof_split_fitsD16 hB.thr hB.good.fits hside _)
    (safeD_roundsRev H.hcs' H.hc' m hB.base hB.supR hB.memR)

theorem proof_knownR (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} (hw : Supports (↑D : Set 𝔸) w) (fl : Bool) :
    Known (E.loop M sem c' F) D (Cfg.one σ.toTbl t w p (σ.tok.val t))
      ((σ.sansD16 t, g₁, q), fl) :=
  ⟨((hB.known.env.mono hB.sub).resume H.hW H.hM H.hE H.hI H.hsem H.hcs'.resume hB.base
      fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q hq).gate
      fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q.2.2 hq,
    hB.proof_sup_one hw, fun π hπ => Prod.ext (hB.proof_sup_state hside π hπ) rfl⟩

theorem proof_transfer (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) (fl : Bool) :
    Sys.XLe
      (sys M sem (E.loop M sem c F) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem (E.loopRD16 M sem K₀ c lam rho F) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) := by
  have hle := H.hle m D a b p hB.base hB.supL hB.supR hB.eq hB.memL hB.memR
  have hF' : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q) :=
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q hq
  -- the rounds of `c`, seen at the common type
  have hS1 := gate_sim_rel (M := M) (sem := sem) (E₁ := E.resume M sem (Tree.go c) F)
    (E₂ := E.guess M sem (GoesD16 K₀ c lam) F)
    (ok₁ := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (ok₂ := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (Rt := Img lam) (Rx := ImgX lam) (Rq₀ := Eq)
    (I := fun u => KeptRev M sem t (fun D => sumPost Set.univ (JL D)) u.1 u.2.1
      ((E.loop M sem c F).part u.2.2))
    (fun c₁ c₂ h hne => by
      have h' : c₂ = Tree.bind c₁ (Tree.rmap lam) := h
      rw [h']
      exact head_img lam hne)
    (fun c₂ h => by
      have h' : c₂ = Tree.bind ⊥ (Tree.rmap lam) := h
      rw [h', Tree.bot_bind])
    (fun z a' h => by
      have h' : Sum.inr a' = Sum.map id lam z := h
      cases z with
      | inl y => cases h'
      | inr a₀ => exact ⟨a₀, rfl⟩)
    (fun q₁ q₂ h => by subst h; rfl)
    (fun q₁ q₂ h hq => h ▸ hq)
    (fun u u' hI hs => KeptRev.sys_step (E := E.loop M sem c F) (sumPost_mono H.hJ) hI hs)
    (fun u acc u' hI hm => KeptRev.sys_move (E := E.loop M sem c F) (sumPost_mono H.hJ) hI hm)
    (fun u q' B N l l' acc q₁ hI hq hl ho hm => by
      subst hq
      have h1 := resume_guess
        (Rs := fun (z : Y ⊕ A) (r : Part 𝔸 W Fml) (w : Tree (thrSigF 𝔸 Fml S).R Y) =>
          w = Tree.go c z ∧ ∀ a₀, z = Sum.inr a₀ → (a₀, r) ∈ K₀) hm
        (fun s z r o e => ⟨rfl, fun a₀ ha₀ => by
          subst ha₀
          exact H.hJK _ (hI.out s _ _ (ho s _ r o e)).2⟩)
      refine ⟨q₁, guess_map h1 hl (fun s z z' r o w _ hx hw => ?_), rfl⟩
      have hx' : z' = Sum.map id lam z := hx
      subst hx'
      obtain ⟨rfl, hK⟩ := hw
      cases z with
      | inl y => exact rfl
      | inr a₀ => exact ⟨a₀, rfl, hK a₀ rfl, rfl⟩)
  have hX1 := Sys.XLe.of_sim hS1 (fun u v h => Prod.ext h.2.2.1.1.symm h.2.2.1.2)
    (u := (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)))
    (v := (D, Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c m a) (Tree.rmap lam)) p (σ.tok.val t),
      ((σ.sansD16 t, g₁, q), fl)))
    ⟨rfl, proof_prel_singleD16 _ _ _ _ rfl, ⟨rfl, rfl⟩,
      proof_kept_oneD16 (proof_split_fitsD16 hB.thr hB.good.fits hside _)
        (safeD_roundsRev H.hcs H.hc m hB.base hB.supL hB.memL)⟩
  -- the order, beside the environment that chooses
  have hNC : (E.loopCD16 M sem K₀ c lam F).Named D :=
    ((hB.known.env.mono hB.sub).guess H.hW H.hM H.hE H.hI H.hsem
      (fun π hπ => H.proof_goes_smul π fun a ha => hπ a (hB.base ha))
      (fun z r u h s hs => H.proof_goes_supports z r u h s (hB.base.trans hs)) hF').gate
      fun π hπ q hq => hF' π hπ q.2.2 hq
  have hP := LeRev.poolLe (E := E.loopCD16 M sem K₀ c lam F) H.hW H.hM H.hE H.hI H.hsem hle
    (Finset.Subset.refl D)
    (σ := Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c m a) (Tree.rmap lam)) p (σ.tok.val t))
    (t := t) (FMap.val_single_self _ _) (q := ((σ.sansD16 t, g₁, q), fl))
    ⟨hNC, hB.proof_sup_one hle.safe.supports, fun π hπ => Prod.ext (hB.proof_sup_state hside π hπ) rfl⟩
    (good_one_of_safeDRev hle.safe (Finset.Subset.refl D) (stopOk_empty _)
      (proof_split_fitsD16 hB.thr hB.good.fits hside _))
  rw [Cfg.proof_setThr_oneD16] at hP
  -- the rounds of `c'`, seen at the common type
  have hS3 := gate_sim_rel (M := M) (sem := sem) (E₁ := E.guess M sem (GoesD16 K₀ c lam) F)
    (E₂ := E.guess M sem (fun z : Y ⊕ A' => GoesD16 K₀ c lam (Sum.map id rho z)) F)
    (ok₁ := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (ok₂ := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (Rt := fun v w => Img rho w v) (Rx := fun y x => ImgX rho x y) (Rq₀ := Eq)
    (I := fun _ => True)
    (fun c₁ c₂ h hne => by
      have h' : c₁ = Tree.bind c₂ (Tree.rmap rho) := h
      subst h'
      exact (head_img rho fun e => hne (by rw [e, Tree.bot_bind])).flip)
    (fun c₂ h => img_bot (Eq.symm h))
    (fun z a' h => ⟨rho a', h⟩)
    (fun q₁ q₂ h => by subst h; rfl)
    (fun q₁ q₂ h hq => h ▸ hq)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun u q' B N l l' acc q₁ _ hq hl _ hm => by
      subst hq
      refine ⟨q₁, guess_map hm hl (fun s z z' r o w _ hx hw => ?_), rfl⟩
      have hx' : z = Sum.map id rho z' := hx
      subst hx'
      exact hw)
  have hX3 := Sys.XLe.of_sim hS3 (fun u v h => Prod.ext h.2.2.1.1.symm h.2.2.1.2)
    (u := (D, Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c' m b) (Tree.rmap rho)) p
      (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)))
    (v := (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)))
    ⟨rfl, proof_prel_singleD16 _ _ _ _ rfl, ⟨rfl, rfl⟩, trivial⟩
  exact (hX1.trans hP.proof_xleD16).trans hX3

theorem proof_take (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) {fl : Bool}
    {acc : Bool}
    {w₁ w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (hV : (sys M sem (E.loop M sem c' F)).Reach
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) w₁)
    (hmv : (sys M sem (E.loopRD16 M sem K₀ c lam rho F)).move w₁ acc w₂)
    (hTk : Take E (fun z : Y ⊕ A' => GoesD16 K₀ c lam (Sum.map id rho z))
      (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2) w₁ acc w₂)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hBw : BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) v')
    (hrv : (sys M sem E).Reach (D_R, σ, q) v') :
    ∃ (a₂ : A) (b' : A') (r' : Part 𝔸 W Fml),
      w₁.2.1.out.val t = some (Sum.inr b', r') ∧ (w₁.2.2.2 = true ∨ F w₁.2.2.1.2.2) ∧
      v'.2.2 = w₁.2.2.1.2.2 ∧
      BdryD16 M sem E JL JR sd c' lam rho t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ b' r' ∧
      BRel sem E (Tree.go c') (w₂.1, w₂.2.1, w₂.2.2.1)
        (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) r', v'.2.2) ∧
      KeptRev M sem t (fun _ => ∅) w₂.1 w₂.2.1 w₂.2.2.1.2.1 := by
  obtain ⟨Dw, σw, ⟨σ₂, g₁w, qw⟩, flw⟩ := w₁
  obtain ⟨D₂, σ₂', x₂'⟩ := w₂
  obtain ⟨D₃, σ₃, q₃⟩ := v'
  obtain ⟨s, b', r', u, g₁', ho, hRs, hfl, hsp, hso, hside', hDw, hw₂⟩ := hTk
  obtain ⟨a₂, hlam, hK₂, rfl⟩ :
      ∃ a₂, lam a₂ = rho b' ∧ (a₂, r') ∈ K₀ ∧ u = Tree.dagger c a₂ := hRs
  have hDw' : Dw ⊆ D₂ := hDw
  have hw₂' : (σ₂', x₂') = ((σw.dropOut s).dropTok s,
      (((σ₂.setThr s (Tree.dagger c a₂) r').putTok s (σw.tok.val s), g₁', qw), flw || acc)) := hw₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw₂'
  -- the result is of `t`, in the invariant
  have hKw : KeptRev M sem t (fun D => sumPost Set.univ (JR D)) Dw σw g₁w :=
    KeptRev.reach (E := E.loop M sem c' F) (sumPost_mono H.hJ') hV (hB.proof_keptR H hside m)
  obtain ⟨rfl, hmem⟩ := hKw.out s _ _ ho
  have hmem' : (b', r') ∈ JR Dw := hmem
  have hDDw : D ⊆ Dw := reach_names hV
  have hKnw : Known (E.loop M sem c' F) Dw σw ((σ₂, g₁w, qw), flw) :=
    Known.reach H.hW hV (hB.proof_knownR H hF hside
      (safeD_roundsRev H.hcs' H.hc' m hB.base hB.supR hB.memR).supports fl)
  obtain ⟨htw, hbw, hrw⟩ := Cfg.supports_out hKnw.pool ho
  have hp : σw.pool.val s = none := by
    obtain ⟨wz, hFz⟩ := hKw.good.fits
    exact FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hFz.out hm (FMap.mem_dom_of_eq_some ho)
  have hdom : ∀ s', s' ∈ σw.out.dom → s' = s := fun s' hs' => by
    obtain ⟨⟨x, p'⟩, hx⟩ := FMap.mem_dom_iff.1 hs'
    exact (hKw.out s' x p' hx).1
  -- the pool of the loop of `c'`
  obtain ⟨hthr₃, rfl, hnext⟩ := BRel.take (D₂ := D₂) (D_L := D₂) hBw ho hp hdom hside'
  have hD₃ : D₃ ⊆ Dw := BRel.proof_subD16 hBw
  have hK₃ : Known E D₃ σ₃ q₃ := Known.reach H.hW hrv hB.known
  have hG₃ : GoodRev M sem D₃ σ₃ (E.part q₃) := GoodRev.reach hrv hB.good
  have hfit : Fits sem (σ₃.setThr s (Tree.dagger c a₂) r') (E.part q₃) := by
    obtain ⟨-, -, -, hrest⟩ := replace_start hthr₃ hG₃.fits
    exact (hrest _).2
  -- the states
  have hsd₂ : sd ⊆ D₂ := hB.base.trans (hDDw.trans hDw')
  have hsupb : Supports (↑Dw : Set 𝔸) b' := fun π hπ =>
    Sum.inr.inj ((supports_iff_supp.2 hbw) π hπ)
  have hsupR : Supports (↑D₂ : Set 𝔸) (Tree.ret b' : Tree (thrSigF 𝔸 Fml S).R A') :=
    proof_supports_ret_selfD16 (hsupb.mono (Finset.coe_subset.2 hDw'))
  have hc₀ : supp (lam a₂) ⊆ Dw := by
    rw [hlam]
    exact supp_subset (H.hrho.apply_of (hB.base.trans hDDw) hsupb)
  have ha₂ : supp a₂ ⊆ Dw :=
    (H.hN a₂ r' hK₂).trans (Finset.union_subset (Finset.union_subset (hB.base.trans hDDw) hc₀) hrw)
  have hsupL : Supports (↑D₂ : Set 𝔸) (Tree.ret a₂ : Tree (thrSigF 𝔸 Fml S).R A) :=
    proof_supports_ret_selfD16 (supports_iff_supp.2 (ha₂.trans hDw'))
  have hmemR : (b', r') ∈ JR D₂ := H.hJ' Dw D₂ hDw' hmem'
  have hmemL : (a₂, r') ∈ JL D₂ :=
    H.hKJ D₂ a₂ b' r' hsd₂ hK₂ hmemR hlam hsupL (hrw.trans hDw')
  -- no result is left
  have hK₂' : KeptRev M sem s (fun D => sumPost Set.univ (JR D)) D₂ ((σw.dropOut s).dropTok s)
      g₁' :=
    KeptRev.sys_move (E := E.loopRD16 M sem K₀ c lam rho F) (sumPost_mono H.hJ')
      (u := (Dw, σw, ((σ₂, g₁w, q₃), flw))) hKw hmv
  refine ⟨a₂, b', r', ho, hfl, rfl,
    ⟨hD₃.trans hDw', hsd₂, hthr₃, hK₃, hG₃, hlam, hmemL, hmemR, hsupL, hsupR⟩,
    hnext hfit hDw' (Finset.Subset.refl _), hK₂'.gone hp fun s' => ?_⟩
  by_cases hs' : s' = s
  · subst hs'
    exact FMap.val_erase_self _ _
  · show (σw.out.erase s).val s' = none
    rw [FMap.val_erase_of_ne _ hs']
    exact FMap.not_mem_dom_iff.1 fun hm => hs' (hdom s' hm)

theorem proof_start (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    BdryD16 M sem E JL JR sd c' lam rho t D D (Cfg.one T t (Tree.dagger c' b) p o) q a b p := by
  have hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' b) p :=
    Machine.SafeDRev.dagger H.hcs' H.hc' hsd hb hmR
  exact ⟨Finset.Subset.refl D, hsd, FMap.val_single_self _ _, hK.known hs.supports,
    good_one_of_safeDRev hs (Finset.Subset.refl D) (stopOk_empty _) (fits_one_iff.1 hF), heq, hmL,
    hmR, ha, hb⟩

end BdryD16

end BdryD16

end Pool

end SSA
