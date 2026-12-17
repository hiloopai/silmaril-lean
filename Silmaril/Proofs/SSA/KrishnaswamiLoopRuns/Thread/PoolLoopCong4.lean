module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong4.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong4.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

theorem proof_lr_validRuns_dagger_lift (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸} {a : A} {r : Part 𝔸 W Fml}
    (h : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r) :
    ValidRuns M sem leftPost (fun _ => ∅) D (Tree.dagger (Tree.lift c) a) r := by
  rw [Tree.dagger_lift]
  have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun y : Y => (Tree.ret (Sum.inl y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) :=
    fun π _ y => by rw [Tree.smul_ret, Sum.smul_inl]
  exact ValidRuns.bind hW hM hE hI hsem hd (Finset.empty_subset D) h fun D' y p' _ hsup _ =>
    ValidRuns.ret (x := (Sum.inl y : Y ⊕ A)) (Machine.supports_ret_inl.2 hsup) fun _ _ => ⟨y, rfl⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Gone.proof_lr_estep {Q : Type u} {part : Q → Part 𝔸 W Fml} {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : Gone t v) (hs : EStep M sem part v v') :
    Gone t v' := by
  cases hs with
  | @mk D σ σ' q s B N z hF hst hd =>
    obtain ⟨htD, hp, ho⟩ := h
    have htB : t ∉ B := fun hb => Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ htD)
    have hts : t ≠ s := fun e => by
      subst e
      exact FMap.not_mem_dom_iff.2 hp hst.mem_pool
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ htD),
      (hst.pool_val_other hts htB).trans hp, ?_⟩
    by_cases hret : ∃ y p, σ.pool.val s = some (Tree.ret y, p)
    · obtain ⟨y, p, hy⟩ := hret
      obtain ⟨-, -, rfl⟩ := hst.ret_inv hy
      simpa [Cfg.dropThr, Cfg.putOut, FMap.val_insert_of_ne _ hts] using ho
    · rw [hst.out_eq fun x p e => hret ⟨x, p, e⟩]
      exact ho

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Gone.proof_lr_emove {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop} {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : Gone t v) (hm : EMove sem part mv v v') :
    Gone t v' := by
  cases hm with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
    obtain ⟨htD, hp, ho⟩ := h
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ htD), ?_, ?_⟩
    · show σ'.pool.val t = none
      rw [hmv.ids.1]
      exact hp
    · show σ'.out.val t = none
      cases h' : σ'.out.val t with
      | none => rfl
      | some e =>
        rw [hmv.out_sub h'] at ho
        cases ho

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Gone.proof_lr_reach {E : Env 𝔸 W Fml X} {t : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Gone t u) (hr : (sys M sem E).Reach u u') : Gone t u' := by
  induction hr with
  | refl => exact h
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · exact ih.proof_lr_estep hs
    · exact ih.proof_lr_emove hm

theorem Valid.proof_lr_noOut {E : Env 𝔸 W Fml X} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Valid M sem E Post Sp t u) (hg : Gone t u) : NoOut M sem E u := by
  intro w hr s
  cases hs : w.2.1.out.val s with
  | none => rfl
  | some e =>
    obtain rfl := ((h.okAt hr).out s e.1 e.2 hs).1
    rw [(hg.proof_lr_reach hr).2.2] at hs
    cases hs

section Hyp

variable {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C}

theorem LoopHypRuns.proof_lr_mono {sd' : Finset 𝔸} (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (h : sd ⊆ sd') : LoopHypRuns M sem JL JR K₀ sd' c c' lam rho where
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
  hfin := fun D a b p hD => H.hfin D a b p (h.trans hD)

theorem LoopHypRuns.proof_lr_goes_smul (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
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

theorem LoopHypRuns.proof_lr_goes_supports (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (z : Y ⊕ C)
    (r : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u)
    (s : Finset 𝔸) (hs : sd ⊆ s) (hz : supp z ⊆ s) (hr : supp r ⊆ s) :
    Supports (↑s : Set 𝔸) u := by
  have hsup : Supports (↑s : Set 𝔸) z := supports_iff_supp.2 hz
  cases z with
  | inl y =>
    have hu : u = Tree.ret y := h
    rw [hu]
    exact supports_ret_selfD16 fun π hπ => Sum.inl.inj (hsup π hπ)
  | inr c₀ =>
    obtain ⟨a, rfl, hK, rfl⟩ : ∃ a, lam a = c₀ ∧ (a, r) ∈ K₀ ∧ u = Tree.dagger c a := h
    have hc₀ : supp (lam a) ⊆ s := supp_subset fun π hπ => Sum.inr.inj (hsup π hπ)
    have ha : supp a ⊆ s :=
      (H.hN a r hK).trans (Finset.union_subset (Finset.union_subset hs hc₀) hr)
    exact H.hcs.dagger.apply_of hs (supports_iff_supp.2 ha)

theorem LoopHypRuns.proof_lr_map_rho_smul (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ sd, π a = a) (z : Y ⊕ A') :
    π • (Sum.map id rho z : Y ⊕ C) = Sum.map id rho (π • z) := by
  cases z with
  | inl y => rfl
  | inr b =>
    show π • (Sum.inr (rho b) : Y ⊕ C) = Sum.inr (rho (π • b))
    rw [Sum.smul_inr, H.hrho π hπ b]

theorem LoopHypRuns.proof_lr_goesR_smul (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ sd, π a = a) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam (Sum.map id rho z) r u) :
    GoesD16 K₀ c lam (Sum.map id rho (π • z)) (π • r) (π • u) := by
  rw [← H.proof_lr_map_rho_smul π hπ z]
  exact H.proof_lr_goes_smul π hπ _ r u h

theorem LoopHypRuns.proof_lr_goesR_supports (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (z : Y ⊕ A')
    (r : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y)
    (h : GoesD16 K₀ c lam (Sum.map id rho z) r u)
    (s : Finset 𝔸) (hs : sd ⊆ s) (hz : supp z ⊆ s) (hr : supp r ⊆ s) :
    Supports (↑s : Set 𝔸) u := by
  refine H.proof_lr_goes_supports _ r u h s hs (supp_subset fun π hπ => ?_) hr
  rw [H.proof_lr_map_rho_smul π (fun a ha => hπ a (Finset.mem_coe.2 (hs ha))) z,
    (supports_iff_supp.2 hz) π hπ]

theorem LoopHypRuns.proof_lr_valid_rounds (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ JL D) :
    ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (JL D)) (fun _ => ∅) D
      (Tree.rounds c n a) p :=
  ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc n hsd ha hm

theorem LoopHypRuns.proof_lr_valid_rounds' (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ JR D) :
    ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (JR D)) (fun _ => ∅) D
      (Tree.rounds c' n b) p :=
  ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ' H.hcs' H.hc' n hsd hb hm

theorem LoopHypRuns.proof_lr_valid_dagger (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ JL D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  ValidRuns.dagger H.hW H.hM H.hE H.hI H.hsem (Post := fun _ => Set.univ)
    (fun _ _ _ => subset_rfl) H.hcs H.hc hsd ha hm

theorem LoopHypRuns.proof_lr_valid_dagger' (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    {D : Finset 𝔸} {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ JR D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' b) p :=
  ValidRuns.dagger H.hW H.hM H.hE H.hI H.hsem (Post := fun _ => Set.univ)
    (fun _ _ _ => subset_rfl) H.hcs' H.hc' hsd hb hm

theorem LoopHypRuns.proof_lr_valid_rounds_lam (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ JL D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap lam)) p := by
  refine ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem (funSupports_rmap H.hlam) hsd
    (H.proof_lr_valid_rounds n hsd ha hm) fun D' x p' hD hx _ => ?_
  cases x with
  | inl y =>
    exact ValidRuns.ret (x := (Sum.inl y : Y ⊕ C))
      (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hx)) fun _ _ => trivial
  | inr a₁ =>
    exact ValidRuns.ret (x := (Sum.inr (lam a₁) : Y ⊕ C))
      (Machine.supports_ret_inr.2 (supports_ret_image H.hlam
        (hsd.trans hD) (Machine.supports_ret_inr.1 hx))) fun _ _ => trivial

theorem LoopHypRuns.proof_lr_valid_rounds_rho (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ JR D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c' n b) (Tree.rmap rho)) p := by
  refine ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem (funSupports_rmap H.hrho) hsd
    (H.proof_lr_valid_rounds' n hsd hb hm) fun D' x p' hD hx _ => ?_
  cases x with
  | inl y =>
    exact ValidRuns.ret (x := (Sum.inl y : Y ⊕ C))
      (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hx)) fun _ _ => trivial
  | inr b₁ =>
    exact ValidRuns.ret (x := (Sum.inr (rho b₁) : Y ⊕ C))
      (Machine.supports_ret_inr.2 (supports_ret_image H.hrho
        (hsd.trans hD) (Machine.supports_ret_inr.1 hx))) fun _ _ => trivial

end Hyp

theorem proof_lr_loop_prefix_runs (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A}
    {r : Part 𝔸 W Fml} {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {t : 𝔸}
    (hthr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r))
    (hleft : FRelOf sem E (Sound M sem E) (Tree.go c) (D, σc, qc) (D, σ₁, x))
    (F : E.Q → Prop)
    (hval : Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x))
    (b : Bool)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c m a) r, (x, b))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) := by
  have hw : Tree.bind (Tree.dagger (Tree.lift c) a) (Tree.go c) =
      Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c) :=
    (Tree.dagger_lift_cont c a).trans (Tree.go_inr c a).symm
  have hRP : FRelOf sem E (Sound M sem E) (Tree.go c) (D, σc, qc)
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x) :=
    hleft.setPool (fun ρ hρ => hρ.cont_setThr hthr hw)
      (by rw [Cfg.ids_setThr hthr]; exact hleft.ids)
  obtain ⟨⟨D₁, σi, x₁⟩, hv₁, hR₁⟩ := (resume_split_sound hW).reach hRP hr
  have hr₁ : (sys M sem (E.resume M sem (Tree.go c) F)).Reach
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x) (D₁, σi, x₁) :=
    reach_resume_iff.2 hv₁
  obtain ⟨_, hw₁, -, b₁, rfl⟩ := (gate_of_inv (M := M) (sem := sem)
    (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (I := fun u => Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t u)
    (fun u u' h hs => h.tr (Or.inl hs))
    (fun u acc u' h hm => h.tr (Or.inr ⟨acc, hm⟩))
    (fun u h s a' r' ho => by
      obtain ⟨-, y, hy⟩ := h.here.2.out s _ _ ho
      cases hy)).reach ⟨hval, b, rfl⟩ hr₁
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

section BdrySound

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace BdrySound

theorem proof_lr_validL (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  H.proof_lr_valid_dagger hB.base hB.supL hB.memL

theorem proof_lr_soundL_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    Sound M sem E (D, σ.setThr t (Tree.dagger c a) p, q) := by
  have hK : Known E D (σ.setThr t (Tree.dagger c a) p) q :=
    (hB.known.mono hB.sub).setThr hB.thr (hB.proof_lr_validL H).sup
  have hfit : Fits sem (σ.setThr t (Tree.dagger c a) p) (E.part q) := by
    obtain ⟨-, -, -, hrest⟩ := replace_start hB.thr hB.fits
    exact (hrest _).2
  refine (H.hfin D a b p hB.base hB.supL hB.supR hB.eq hB.memL hB.memR).sound_back
    H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) (hB.proof_lr_validL H)
    (FMap.val_insert_self _ _ _) hK hfit (stopOk_empty _) ?_
  rw [Cfg.setThr_setThr, Cfg.setThr_self hB.thr]
  exact hB.sound.mono hB.sub

omit [Nominal 𝔸 C] in
theorem proof_lr_start_of (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    {E' : Env 𝔸 W Fml Z} [MulAction (FinPerm 𝔸) E'.Q] {x : E'.Q} (hN : E'.Named D)
    (hx : Supports (↑D : Set 𝔸) x) : Start E' D σ.toTbl t p (σ.tok.val t) x :=
  have hpool := (hB.known.mono hB.sub).pool
  ⟨hN, hB.tid, (Cfg.supports_iff.1 hpool).1, hB.part,
    fun _ hQ => (Cfg.supports_tok hpool hQ).2, hx⟩

theorem proof_lr_named_resume (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {k : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} (hk : FunSupports (↑sd : Set 𝔸) k) :
    (E.resume M sem (Tree.go k) F).Named D :=
  (hB.known.env.mono hB.sub).resume H.hW H.hM H.hE H.hI H.hsem hk.resume hB.base
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q hq

theorem proof_lr_named_loop (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {k : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} (hk : FunSupports (↑sd : Set 𝔸) k) :
    (E.loop M sem k F).Named D :=
  (hB.proof_lr_named_resume H hF hk).gate fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q.2.2 hq

theorem proof_lr_named_loopC (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) :
    (E.loopCD16 M sem K₀ c lam F).Named D :=
  ((hB.known.env.mono hB.sub).guess H.hW H.hM H.hE H.hI H.hsem
    (fun π hπ => H.proof_lr_goes_smul π fun a ha => hπ a (hB.base ha))
    (fun z r u h s hs => H.proof_lr_goes_supports z r u h s (hB.base.trans hs))
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q hq).gate
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q.2.2 hq

theorem proof_lr_named_loopR (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) :
    (E.loopRD16 M sem K₀ c lam rho F).Named D :=
  ((hB.known.env.mono hB.sub).guess H.hW H.hM H.hE H.hI H.hsem
    (fun π hπ => H.proof_lr_goesR_smul π fun a ha => hπ a (hB.base ha))
    (fun z r u h s hs => H.proof_lr_goesR_supports z r u h s (hB.base.trans hs))
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q hq).gate
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q.2.2 hq

theorem proof_lr_frelL_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) :
    FRelOf sem E (Sound M sem E) (Tree.go c) (D, σ.setThr t (Tree.dagger c a) p, q)
      (D, Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) := by
  have h := split_frel_of (I := Sound M sem E) (d := Tree.go c) hB.thr hB.fits hside hB.ids
    (Tree.ret (Sum.inr a)) (by rw [Tree.go_inr]; exact hB.proof_lr_soundL_runs H)
  rwa [Tree.go_inr] at h

theorem proof_lr_prefix_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (fl : Bool) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, σ.setThr t (Tree.dagger c a) p, q) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach
        (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) := by
  have hval : Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t
      (D, Cfg.one σ.toTbl t (Tree.dagger (Tree.lift c) a) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) :=
    (proof_lr_validRuns_dagger_lift H.hW H.hM H.hE H.hI H.hsem (hB.proof_lr_validL H)).valid H.hW
      (Finset.Subset.refl D) (hB.proof_lr_start_of (hB.proof_lr_named_resume H hF H.hcs) (hB.sup_state hside))
      (stopOk_empty _) (split_fitsD16 hB.thr hB.fits hside _)
  have h := proof_lr_loop_prefix_runs (M := M) H.hW
    (σ₁ := Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t))
    (x := (σ.sansD16 t, g₁, q)) (FMap.val_single_self _ _) (hB.proof_lr_frelL_runs H hside) F
    (by rw [Cfg.setThr_oneD16]; exact hval) fl hr
  simpa only [Cfg.setThr_oneD16] using h

theorem proof_lr_validR (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) (fl : Bool) :
    Valid M sem (E.loopRD16 M sem K₀ c lam rho F) (fun D => sumPost Set.univ (JR D)) (fun _ => ∅) t
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) :=
  (H.proof_lr_valid_rounds' m hB.base hB.supR hB.memR).valid H.hW (Finset.Subset.refl D)
    (hB.proof_lr_start_of (hB.proof_lr_named_loopR H hF) (fun π hπ => Prod.ext (hB.sup_state hside π hπ) rfl)) (stopOk_empty _)
    (split_fitsD16 hB.thr hB.fits hside _)

theorem proof_lr_transfer_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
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
  have hS1 := gate_sim_rel (M := M) (sem := sem) (E₁ := E.resume M sem (Tree.go c) F)
    (E₂ := E.guess M sem (GoesD16 K₀ c lam) F)
    (ok₁ := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (ok₂ := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (Rt := Img lam) (Rx := ImgX lam) (Rq₀ := Eq)
    (I := fun u => Valid M sem (E.loop M sem c F) (fun D => sumPost Set.univ (JL D))
      (fun _ => ∅) t u)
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
    (fun u u' hI hs => hI.tr (Or.inl hs))
    (fun u acc u' hI hm => hI.tr (Or.inr ⟨acc, hm⟩))
    (fun u q' B N l l' acc q₁ hI hq hl ho hm => by
      subst hq
      have h1 := resume_guess
        (Rs := fun (z : Y ⊕ A) (r : Part 𝔸 W Fml) (w : Tree (thrSigF 𝔸 Fml S).R Y) =>
          w = Tree.go c z ∧ ∀ a₀, z = Sum.inr a₀ → (a₀, r) ∈ K₀) hm
        (fun s z r o e => ⟨rfl, fun a₀ ha₀ => by
          subst ha₀
          exact H.hJK _ (hI.here.2.out s _ _ (ho s _ r o e)).2⟩)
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
    ⟨rfl, prel_singleD16 _ _ _ _ rfl, ⟨rfl, rfl⟩,
      (H.proof_lr_valid_rounds m hB.base hB.supL hB.memL).valid H.hW (Finset.Subset.refl D)
        (hB.proof_lr_start_of (hB.proof_lr_named_loop H hF H.hcs) (fun π hπ => Prod.ext (hB.sup_state hside π hπ) rfl)) (stopOk_empty _)
        (split_fitsD16 hB.thr hB.fits hside _)⟩
  have hNC : (E.loopCD16 M sem K₀ c lam F).Named D := hB.proof_lr_named_loopC H hF
  have hvL := H.proof_lr_valid_rounds_lam m hB.base hB.supL hB.memL
  have hvR := H.proof_lr_valid_rounds_rho m hB.base hB.supR hB.memR
  have hP := ShowsLeS.poolLe (E := E.loopCD16 M sem K₀ c lam F) H.hW H.hM H.hE H.hI H.hsem hle
    hvR.sup (Finset.Subset.refl D)
    (σ := Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c m a) (Tree.rmap lam)) p (σ.tok.val t))
    (t := t) (FMap.val_single_self _ _) (q := ((σ.sansD16 t, g₁, q), fl))
    ⟨hNC, hB.sup_one hvL.sup, fun π hπ => Prod.ext (hB.sup_state hside π hπ) rfl⟩
    (Valid.sound (hvL.valid H.hW (Finset.Subset.refl D)
      (hB.proof_lr_start_of hNC (fun π hπ => Prod.ext (hB.sup_state hside π hπ) rfl)) (stopOk_empty _)
      (split_fitsD16 hB.thr hB.fits hside _)))
    (stopOk_empty _)
  rw [Cfg.setThr_oneD16] at hP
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
    ⟨rfl, prel_singleD16 _ _ _ _ rfl, ⟨rfl, rfl⟩, trivial⟩
  exact (hX1.trans hP.xleD16).trans hX3

theorem proof_lr_take_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) {fl : Bool}
    {acc : Bool}
    {w₁ w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (hV : (sys M sem (E.loopRD16 M sem K₀ c lam rho F)).Reach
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
      BdrySound M sem E JL JR sd c' lam rho t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ b' r' ∧
      BRel sem E (Tree.go c') (w₂.1, w₂.2.1, w₂.2.2.1)
        (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) r', v'.2.2) ∧
      NoOut M sem (E.loopRD16 M sem K₀ c lam rho F) w₂ := by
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
  have hVw : Valid M sem (E.loopRD16 M sem K₀ c lam rho F) (fun D => sumPost Set.univ (JR D))
      (fun _ => ∅) t (Dw, σw, ((σ₂, g₁w, qw), flw)) :=
    (hB.proof_lr_validR H hF hside m fl).reach hV
  obtain ⟨rfl, hmem⟩ := hVw.here.2.out s _ _ ho
  have hmem' : (b', r') ∈ JR Dw := hmem
  have hDDw : D ⊆ Dw := reach_names hV
  have hKnw : Known (E.loopRD16 M sem K₀ c lam rho F) Dw σw ((σ₂, g₁w, qw), flw) :=
    Known.reach H.hW hV ⟨hB.proof_lr_named_loopR H hF,
      hB.sup_one (H.proof_lr_valid_rounds' m hB.base hB.supR hB.memR).sup, fun π hπ => Prod.ext (hB.sup_state hside π hπ) rfl⟩
  obtain ⟨htw, hbw, hrw⟩ := Cfg.supports_out hKnw.pool ho
  have hp : σw.pool.val s = none := by
    obtain ⟨wz, hFz⟩ := hVw.here.1.fits
    exact FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hFz.out hm (FMap.mem_dom_of_eq_some ho)
  have hdom : ∀ s', s' ∈ σw.out.dom → s' = s := fun s' hs' => by
    obtain ⟨⟨x, p'⟩, hx⟩ := FMap.mem_dom_iff.1 hs'
    exact (hVw.here.2.out s' x p' hx).1
  obtain ⟨hthr₃, rfl, hnext⟩ := BRel.take (D₂ := D₂) (D_L := D₂) hBw ho hp hdom hside'
  have hD₃ : D₃ ⊆ Dw := BRel.subD16 hBw
  have hK₃ : Known E D₃ σ₃ q₃ := Known.reach H.hW hrv hB.known
  have hG₃ : Sound M sem E (D₃, σ₃, q₃) := hB.sound.reach hrv
  have hfit : Fits sem (σ₃.setThr s (Tree.dagger c a₂) r') (E.part q₃) := by
    obtain ⟨-, -, -, hrest⟩ := replace_start hthr₃ hG₃.here.fits
    exact (hrest _).2
  have hsd₂ : sd ⊆ D₂ := hB.base.trans (hDDw.trans hDw')
  have hsupb : Supports (↑Dw : Set 𝔸) b' := fun π hπ =>
    Sum.inr.inj ((supports_iff_supp.2 hbw) π hπ)
  have hsupR : Supports (↑D₂ : Set 𝔸) (Tree.ret b' : Tree (thrSigF 𝔸 Fml S).R A') :=
    supports_ret_selfD16 (hsupb.mono (Finset.coe_subset.2 hDw'))
  have hc₀ : supp (lam a₂) ⊆ Dw := by
    rw [hlam]
    exact supp_subset (H.hrho.apply_of (hB.base.trans hDDw) hsupb)
  have ha₂ : supp a₂ ⊆ Dw :=
    (H.hN a₂ r' hK₂).trans (Finset.union_subset (Finset.union_subset (hB.base.trans hDDw) hc₀) hrw)
  have hsupL : Supports (↑D₂ : Set 𝔸) (Tree.ret a₂ : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 (supports_iff_supp.2 (ha₂.trans hDw'))
  have hmemR : (b', r') ∈ JR D₂ := H.hJ' Dw D₂ hDw' hmem'
  have hmemL : (a₂, r') ∈ JL D₂ :=
    H.hKJ D₂ a₂ b' r' hsd₂ hK₂ hmemR hlam hsupL (hrw.trans hDw')
  have hV₂ := hVw.tr (Or.inr ⟨acc, hmv⟩)
  refine ⟨a₂, b', r', ho, hfl, rfl,
    ⟨hD₃.trans hDw', hsd₂, hthr₃, hK₃, hG₃, hlam, hmemL, hmemR, hsupL, hsupR⟩,
    hnext hfit hDw' (Finset.Subset.refl _),
    hV₂.proof_lr_noOut ⟨hDw' (hDDw hB.tid), hp, FMap.val_erase_self _ _⟩⟩

theorem proof_lr_start_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    BdrySound M sem E JL JR sd c' lam rho t D D (Cfg.one T t (Tree.dagger c' b) p o) q a b p := by
  have hv := H.proof_lr_valid_dagger' hsd hb hmR
  exact ⟨Finset.Subset.refl D, hsd, FMap.val_single_self _ _, hK.known hv.sup,
    (hv.valid H.hW (Finset.Subset.refl D) hK (stopOk_empty _) (fits_one_iff.1 hF)).sound, heq, hmL,
    hmR, ha, hb⟩

end BdrySound

end BdrySound

end Pool

end SSA
