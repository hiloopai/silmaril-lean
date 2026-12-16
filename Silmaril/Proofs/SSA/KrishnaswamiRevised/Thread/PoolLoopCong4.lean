module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong4.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong4.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

theorem proof_safeD_dagger_liftRev {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸} {a : A}
    {r : Part 𝔸 W Fml}
    (h : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r) :
    M.SafeDRev sem leftPost (fun _ => ∅) D (Tree.dagger (Tree.lift c) a) r := by
  rw [Tree.dagger_lift]
  have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun y : Y => (Tree.ret (Sum.inl y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) :=
    fun π _ y => by rw [Tree.smul_ret, Sum.smul_inl]
  exact Machine.SafeDRev.bind hd (Finset.empty_subset D) h fun D' y p' _ hsup _ =>
    Machine.safeD_retRev (Machine.supports_ret_inl.2 hsup) ⟨y, rfl⟩

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 Z] in
theorem FRelRev.proof_ids {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelRev M sem E d u (D₁, σ₁, x)) : σ₁.pool.dom ∪ σ₁.out.dom ⊆ D₁ := by
  obtain ⟨ρ₁, -, -, -, -, -, hids⟩ := h
  exact hids

omit [Nominal 𝔸 Z] in
theorem FRelRev.proof_thr_good {D D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {t : 𝔸} {w₀ : Tree (thrSigF 𝔸 Fml S).R Z}
    {r : Part 𝔸 W Fml} (h : FRelRev M sem E d (D, σ, q) (D₁, σ₁, x))
    (ht : σ₁.pool.val t = some (w₀, r)) :
    σ.pool.val t = some (Tree.bind w₀ d, r) ∧ GoodRev M sem D σ (E.part q) := by
  obtain ⟨σ₂, g₁, q'⟩ := x
  obtain ⟨ρ₁, hP, hJ, -, -, hG, -⟩ := h
  have hJ' : JRel sem E (D₁, σ, q) (D₁, ρ₁, (σ₂, g₁, q')) := hJ
  cases hJ' with
  | mk hsp hside hfit _ hids₂ =>
    obtain ⟨c₀, hc₀, hcc⟩ := hP.thr ht
    obtain rfl : c₀ = Tree.bind w₀ d := hcc
    exact ⟨hsp.pool.left hc₀, hG⟩

end Readings

theorem LoopHypRev.proof_mono {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd sd' : Finset 𝔸}
    {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (H : LoopHypRev M sem J sd c c')
    (h : sd ⊆ sd') : LoopHypRev M sem J sd' c c' where
  hW := H.hW
  hM := H.hM
  hE := H.hE
  hI := H.hI
  hsem := H.hsem
  hJ := H.hJ
  hcs := H.hcs.mono (Finset.coe_subset.2 h)
  hcs' := H.hcs'.mono (Finset.coe_subset.2 h)
  hc := fun D a p hD => H.hc D a p (h.trans hD)
  hc' := fun D a p hD => H.hc' D a p (h.trans hD)
  hle := fun D a p hD => H.hle D a p (h.trans hD)

section Bdry

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}
  {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
  {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}

namespace BdryAtRev

theorem proof_mem (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : (a, r) ∈ J D :=
  ((hB.good.safe t _ r hB.thr).unfold.ret _ rfl).2

theorem proof_sup (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
  Machine.supports_ret_inr.1 (hB.good.safe t _ r hB.thr).supports

theorem proof_id (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : t ∈ D :=
  (Cfg.supports_thr hB.pool hB.thr).1

theorem proof_part (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : supp r ⊆ D :=
  (Cfg.supports_thr hB.pool hB.thr).2.2

theorem proof_safe_dagger (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r :=
  Machine.SafeDRev.dagger H.hcs H.hc hB.base hB.proof_sup hB.proof_mem

theorem proof_safe_rounds (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c m a) r :=
  safeD_roundsRev H.hcs H.hc m hB.base hB.proof_sup hB.proof_mem

theorem proof_safe_rounds' (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c' m a) r :=
  safeD_roundsRev H.hcs' H.hc' m hB.base hB.proof_sup hB.proof_mem

theorem proof_kept' (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    KeptRev M sem t (fun D => sumPost Set.univ (J D)) D (σ₁.setThr t (Tree.rounds c' m a) r)
      x.2.1 :=
  ⟨hB.good.only_setThr hB.thr (hB.proof_safe_rounds' H m), fun s z p ho => by
    have hs : s ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some ho
    rw [hB.right.out_empty] at hs
    exact absurd hs (Finset.notMem_empty _)⟩

theorem proof_named_loop (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) :
    (E.loop M sem c F).Named D :=
  (hB.known.env.resume H.hW H.hM H.hE H.hI H.hsem H.hcs.resume hB.base
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q hq).gate
    fun π hπ q hq => hF π (fun a ha => hπ a (hB.base ha)) q.2.2 hq

theorem proof_known_loop (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (hw : Supports (↑D : Set 𝔸) w) (b : Bool) :
    Known (E.loop M sem c F) D (σ₁.setThr t w r) (x, b) :=
  ⟨hB.proof_named_loop H hF,
    Cfg.supports_setThr hB.pool (Finset.mem_coe.2 hB.proof_id) hw (supports_iff_supp.2 hB.proof_part),
    fun π hπ => Prod.ext (hB.state π hπ) rfl⟩

theorem proof_poolLe (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) (m : ℕ) (b : Bool) :
    PoolLe M sem (E.loop M sem c F) D (σ₁.setThr t (Tree.rounds c m a) r)
      (σ₁.setThr t (Tree.rounds c' m a) r) (x, b) := by
  have hle := LeRev.poolLe (E := E.loop M sem c F) H.hW H.hM H.hE H.hI H.hsem
    (LeRev.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hcs' H.hc H.hc' H.hle m hB.base hB.proof_sup
      hB.proof_mem) (Finset.Subset.refl D)
    (show (σ₁.setThr t (Tree.rounds c m a) r).pool.val t = some (Tree.rounds c m a, r) from
      FMap.val_insert_self _ _ _)
    (hB.proof_known_loop H hF (hB.proof_safe_rounds H m).supports b)
    (hB.good.only_setThr hB.thr (hB.proof_safe_rounds H m)).good
  rwa [Cfg.setThr_setThr] at hle

theorem proof_prefix (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (F : E.Q → Prop) (b : Bool)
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
    hB.left.setPool (fun ρ hρ => hρ.cont_setThr hB.thr hw)
      (by rw [Cfg.ids_setThr hB.thr]; exact hB.left.proof_ids)
  obtain ⟨⟨D₁, σi, x₁⟩, hv₁, hR₁⟩ := (resume_splitRev H.hW).reach hRP hr
  have hr₁ : (sys M sem (E.resume M sem (Tree.go c) F)).Reach
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x) (D₁, σi, x₁) :=
    reach_resume_iff.2 hv₁
  -- it has no result on the right: its runs are runs beside the gate
  have hKP : KeptRev M sem t leftPost D (σ₁.setThr t (Tree.dagger (Tree.lift c) a) r) x.2.1 :=
    ⟨hB.good.only_setThr hB.thr (proof_safeD_dagger_liftRev (hB.proof_safe_dagger H)), fun s z p ho => by
      have hs : s ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some ho
      rw [hB.right.out_empty] at hs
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
  exact hR₁.proof_ids

theorem proof_next (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) (m : ℕ) {b₀ bw : Bool}
    {Dw : Finset 𝔸} {σw : Cfg 𝔸 S W Fml (Y ⊕ A)} {xw : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (hU : (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c' m a) r, (x, b₀))
      (Dw, σw, (xw, bw)))
    {s : 𝔸} {a' : A} {r' : Part 𝔸 W Fml} (ho : σw.out.val s = some (Sum.inr a', r')) :
    s = t ∧ ∃ (Dc : Finset 𝔸) (σc₀ : Cfg 𝔸 S W Fml Y) (qc₀ : E.Q), D ⊆ Dc ∧ Dc ⊆ Dw ∧
      Known E Dc σc₀ qc₀ ∧ BRel sem E (Tree.go c) (Dw, σw, xw) (Dc, σc₀, qc₀) ∧
      ∀ u'₀, BRel sem E (Tree.go c') (Dw, σw, xw) u'₀ →
        ∃ ρ'₀, BdryAtRev M sem E J sd c c' t u'₀ Dw
          ((σw.dropOut t).setThr t (Tree.ret (Sum.inr a')) r') xw a' r' σc₀ qc₀ ρ'₀ := by
  have hrn' := hB.proof_safe_rounds' H m
  have hKw : KeptRev M sem t (fun D => sumPost Set.univ (J D)) Dw σw xw.2.1 :=
    KeptRev.reach (E := E.loop M sem c F) (sumPost_mono H.hJ) hU (hB.proof_kept' H m)
  obtain ⟨rfl, -⟩ := hKw.out s _ _ ho
  have hDw : D ⊆ Dw := reach_names hU
  have hKnw : Known (E.loop M sem c F) Dw σw (xw, bw) :=
    Known.reach H.hW hU (hB.proof_known_loop H hF hrn'.supports b₀)
  obtain ⟨htw, haw, hrw⟩ := Cfg.supports_out hKnw.pool ho
  have hza : Supports (↑Dw : Set 𝔸)
      (Tree.ret (Sum.inr a') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) :=
    fun π hπ => by rw [Tree.smul_ret, (supports_iff_supp.2 haw) π hπ]
  obtain ⟨hUn, hGτ⟩ := hKw.unret ho hza
  -- the pool of the loop of `c`
  have hBh := hB.left.hybrid hB.thr (Tree.rounds c' m a)
  obtain ⟨_, hUE, rfl⟩ := (gate_sim (M := M) (sem := sem) (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).reach rfl hU
  obtain ⟨⟨Dc, σc₀, qc₀⟩, hrc, hBc⟩ :=
    (resume_merge H.hW H.hM).reach hBh (reach_resume_iff.1 hUE)
  obtain ⟨hσct, hGc⟩ := hB.left.proof_thr_good hB.thr
  have hsafe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c' m a) (Tree.go c)) r :=
    Machine.SafeDRev.bind H.hcs.resume hB.base hrn' fun D' z p' hD hz hzm => by
      cases z with
      | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.1 hz) trivial
      | inr a'' =>
        exact Machine.SafeDRev.dagger H.hcs H.hc (hB.base.trans hD)
          (Machine.supports_ret_inr.1 hz) hzm
  have hK₀ : Known E Dc σc₀ qc₀ :=
    Known.reach H.hW hrc (Known.setThr hB.known hσct hsafe.supports)
  have hG₀ : GoodRev M sem Dc σc₀ (E.part qc₀) :=
    GoodRev.reach hrc (GoodRev.setThr hGc hσct hsafe (Finset.Subset.refl D) (stopOk_empty _))
  obtain ⟨ρ₀, hPρ₀, hJρ₀, hidsτ⟩ := hBc.unret hUn
  obtain ⟨hDc, hJρ₀'⟩ := hJρ₀.grow
  refine ⟨rfl, Dc, σc₀, qc₀, reach_names hrc, hDc, hK₀, hBc, fun u'₀ hB' => ?_⟩
  obtain ⟨ρ'₀, hPρ', hJρ', -⟩ := hB'.unret hUn
  exact ⟨ρ'₀,
    { thr := FMap.val_insert_self _ _ _
      good := hGτ
      base := hB.base.trans hDw
      pool := Cfg.supports_setThr (Cfg.supports_dropOut hKnw.pool (Finset.mem_coe.2 htw))
        (Finset.mem_coe.2 htw) hza (supports_iff_supp.2 hrw)
      state := fun π hπ => congrArg Prod.fst (hKnw.state π hπ)
      left := ⟨ρ₀, hPρ₀, hJρ₀', Finset.Subset.refl _, fun _ _ => Finset.subset_union_left,
        hG₀.mono hDc, hidsτ⟩
      known := hK₀.mono hDc
      right := hPρ'
      join := hJρ' }⟩

theorem proof_start (H : LoopHypRev M sem J sd c c') {q : E.Q} {T : Tbl 𝔸 W Fml} {p : Part 𝔸 W Fml}
    {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    ∃ (σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
      (ρ' : Cfg 𝔸 S W Fml Y),
      BdryAtRev M sem E J sd c c' t (D, Cfg.one T t (Tree.dagger c' a) p o, q) D σ₁ x a p
        (Cfg.one T t (Tree.dagger c a) p o) q ρ' := by
  have hda : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
    Machine.SafeDRev.dagger H.hcs H.hc hsd ha hm
  have hF₁ : Fits sem (Cfg.one T t (Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c)) p o)
      (E.part q) := by
    rw [Tree.go_inr]
    exact hF
  have hF₁' : Fits sem (Cfg.one T t (Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c')) p o)
      (E.part q) := by
    rw [Tree.go_inr]
    exact fits_one_iff.1 hF
  obtain ⟨g₁, hside, hfit₁, hFR, -⟩ := seq_startRev (M := M) (D := D) (d := Tree.go c)
    (c := Tree.ret (Sum.inr a)) hK.id hF₁
  obtain ⟨g₁', hside', -, -, hBR⟩ := seq_startRev (M := M) (D := D) (d := Tree.go c')
    (c := Tree.ret (Sum.inr a)) hK.id hF₁'
  have hBR₀ := hBR (Tree.ret (Sum.inr a))
  rw [Tree.go_inr] at hside hFR hside' hBR₀
  rw [Cfg.one_dropThr T t (Tree.dagger c' a) (Tree.dagger c a) p o] at hside' hBR₀
  obtain rfl : g₁ = g₁' := hside.func hside'
  obtain ⟨ρ', hPρ', hJρ', -⟩ := hBR₀.unret
    (show Unret (Cfg.one T t (Tree.ret (Sum.inr a)) p o : Cfg 𝔸 S W Fml (Y ⊕ A)).out.dom _ _ from
      Unret.refl _)
  have hK₁ : Known E D (Cfg.one T t (Tree.dagger c a) p o) q := hK.known hda.supports
  have hσ₂ : Supports (↑D : Set 𝔸)
      ((((Cfg.one T t (Tree.dagger c a) p o).dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK₁.pool (Finset.mem_coe.2 hK.id)) (Finset.mem_coe.2 hK.id))
      Tbl.supports_nil
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  refine ⟨_, _, ρ',
    { thr := FMap.val_single_self _ _
      good := ⟨hfit₁, fun s c₁ p₁ hs => ?_⟩
      base := hsd
      pool := Cfg.supports_iff.2 ⟨hK.tbl,
        FMap.supports_single (Finset.mem_coe.2 hK.id)
          (supports_pair (Machine.supports_ret_inr.2 ha) (supports_iff_supp.2 hK.part)),
        FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
        supports_tokOne (Finset.mem_coe.2 hK.id) fun Q hQ => supports_iff_supp.2 (hK.tok Q hQ)⟩
      state := supports_pair hσ₂ (supports_pair hg₁ hK.state)
      left := hFR (good_one_of_safeDRev hda (Finset.Subset.refl D) (stopOk_empty _) hF)
      known := hK₁
      right := hPρ'
      join := hJρ' }⟩
  by_cases hst : s = t
  · subst hst
    rw [show (Cfg.one T s (Tree.ret (Sum.inr a)) p o : Cfg 𝔸 S W Fml (Y ⊕ A)).pool.val s =
      some (Tree.ret (Sum.inr a), p) from FMap.val_single_self _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact Machine.safeD_retRev (Machine.supports_ret_inr.2 ha) ⟨rfl, hm⟩
  · rw [show (Cfg.one T t (Tree.ret (Sum.inr a)) p o : Cfg 𝔸 S W Fml (Y ⊕ A)).pool.val s = none
      from FMap.val_single_of_ne hst _] at hs
    cases hs

end BdryAtRev

end Bdry

end Pool

end SSA
