module

public import Silmaril.SSA.KrishnaswamiB387.RA.Closed.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Forward.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

theorem RInv.proof_done {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {c : St 𝔸 S X × Views 𝔸}
    {m : Mem} (hI : RInv R sem t₀ g D c m σ) (hG : GoodQRev M sem Qr D σ g)
    (hmain : t₀ ∈ σ.pool.dom) {x : X} (hx : c.1.Done x) :
    ∃ (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m ∧ R.Cur (c.2.view Thr.main) pm ∧
      (x, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f := by
  obtain ⟨hR, hC⟩ := hI
  obtain ⟨τz, hF⟩ := hR.whole
  rcases hR.corr.tree Thr.main _ (St.done_iff.1 hx).1 with ⟨c₁, p₁, hp₁, e⟩ | ⟨hnot, -⟩
  · have hp₁' : σ.pool.val t₀ = some (c₁, p₁) := hp₁
    obtain rfl := Tree.forget_eq_ret e.symm
    have hq : (x, p₁) ∈ Qr t₀ D := (hG.safe t₀ _ p₁ hp₁').unfold.ret x rfl
    have hcur := hC.thr t₀ _ p₁ hp₁'
    rw [untid_self] at hcur
    obtain ⟨pm, ⟨f, hf⟩, e, hc⟩ := hcur
    obtain ⟨E, hE, hpE⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hp₁'))
    rw [Cfg.part_thr_of hp₁'] at hpE
    have hfe : R.erase f = E.1 := R.erase_frame (join_comm hf) (by rw [e]; exact hpE.1)
    refine ⟨pm, f, p₁.2, join_comm hf, hc, by rw [e]; exact hq, fun q hq hg => ?_⟩
    obtain ⟨r, hr, er⟩ := R.sub_of_erase (m := f) (h := R.erase q)
      (by rw [hfe]; exact hg.trans (sub_env_of_others hE))
    obtain rfl := R.part_unique hq (hr.trans ⟨pm, join_comm hf⟩) er.symm
    exact hr
  · exact (hnot hmain).elim

theorem RInv.proof_exitsN_avoid9BA (F : Finset 𝔸) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X)
      (B : Finset 𝔸) (x : X) (V : RA.View 𝔸) (m' : Mem),
      RInv R sem t₀ g D c m σ → RPoolExitsN9BA R.MR n c m B x V m' →
      ∃ B₁ x₁ V₁ m₁, Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
        RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
        (∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁ ∧ Sub q m') ∧
        ∀ Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml),
          (∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) → GoodQRev M sem Qr D σ g →
          t₀ ∈ σ.pool.dom →
          ∃ (D₁ : Finset 𝔸) (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m₁ ∧ R.Cur V₁ pm ∧
            (x₁, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D₁ ∧
            ∀ q, Sub q m₁ → Sub (R.erase q) g.1 → Sub q f := by
  intro n
  induction n with
  | zero =>
    intro D c m σ B x V m' hI hn
    cases hn with
    | done hx =>
      exact ⟨∅, x, _, m, rfl, .done hx, Finset.disjoint_empty_left _, fun _ hq _ => ⟨hq, hq⟩,
        fun Qr _ hG hmain => ⟨D, hI.proof_done hG hmain hx⟩⟩
  | succ n ih =>
    intro D c m σ B₀ x V m' hI hn
    cases hn with
    | @step _ _ c' _ m₀ _ B B' _ _ hs htl =>
      -- move the names of the first step away from the names known, from `F` and from all of
      -- the run
      obtain ⟨ρ, hρfix, hρD⟩ :=
        exists_fresh_swap B (D ∪ F ∪ supp c.1 ∪ supp c.2 ∪ supp m ∪ supp (x, V, m'))
      have hfix' : ∀ b, b ∉ B → b ∈ D ∪ F ∪ supp c.1 ∪ supp c.2 ∪ supp m ∪ supp (x, V, m') →
          ρ b = b :=
        fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
      have hρσ : ρ • c.1 = c.1 := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
      have hρ𝒱 : ρ • c.2 = c.2 := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_views hB hb) (by simp [hb])
      have hρc : ρ • c = c := Prod.ext hρσ hρ𝒱
      have hρm : ρ • m = m := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_mem hB hb) (by simp [hb])
      have hs' := hs.smul R.equivariant ρ
      rw [hρc, hρm] at hs'
      have hdD : Disjoint (B.map ρ.toEmbedding) D := hρD.mono_right fun b hb => by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
      have hdF : Disjoint (B.map ρ.toEmbedding) F := hρD.mono_right fun b hb => by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))
      obtain ⟨D', σ', hI', hk⟩ := hI.forward9BA hs' hdD
      -- the rest of the run, carried along `ρ`
      obtain ⟨B₂, x₂, V₂, m₂, heq, hex, hF₂, hsub, hend⟩ :=
        ih D' _ _ σ' _ _ _ _ hI' (htl.smul R.equivariant ρ)
      -- the run as it is: `ρ` fixes the part `q` of `m`, and the rest of the run along `ρ`
      -- keeps it
      have hconc : ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m' := by
        intro q hq hg
        have hρq : ρ • q = q := smul_eq_of_fixes_supp fun b hb => by
          obtain ⟨r, hr⟩ := hq
          have hbm : b ∈ supp m := by
            rw [R.w1 _ _ _ hr]; exact Finset.mem_union_right _ hb
          exact hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_mem hB hbm)
            (by simp [hbm])
        obtain ⟨r, hr⟩ := hI.step_sub hs hq hg
        have h1 : Sub (ρ • q) (ρ • m₀) := ⟨ρ • r, NomSepAlg.join_smul ρ hr⟩
        rw [hρq] at h1
        obtain ⟨r', hr'⟩ := (hsub q h1 hg).2
        have h2 := NomSepAlg.join_smul ρ⁻¹ hr'
        rw [inv_smul_smul, inv_smul_eq_iff.2 hρq.symm] at h2
        exact ⟨_, h2⟩
      refine ⟨B.map ρ.toEmbedding ∪ B₂, x₂, V₂, m₂, ?_, .step hs' hex,
        Finset.disjoint_union_left.2 ⟨hdF, hF₂⟩,
        fun q hq hg => ⟨(hsub q (hI.step_sub hs' hq hg) hg).1, hconc q hq hg⟩,
        fun Qr hm hG hmain => hend Qr hm (hk.good Qr hm hG) (hk.main hmain)⟩
      -- the outcome is fixed by `ρ`
      have hfix : ρ • Res.mk (B ∪ B') (x, V, m') = Res.mk (B ∪ B') (x, V, m') :=
        smul_eq_of_fixes_supp fun b hb => by
          rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at hb
          exact hfix' b hb.2.1 (Finset.mem_union_right _ hb.1)
      rw [← hfix, Res.smul_mk, Finset.map_union, ← Res.nu_mk, ← Res.nu_mk]
      exact congrArg (Res.nu (B.map ρ.toEmbedding)) heq

theorem RInv.proof_exits_avoid9BA {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (hI : RInv R sem t₀ g D c m σ) (h : RPoolExitsV R.MR c m B x V m')
    (F : Finset 𝔸) :
    ∃ B₁ x₁ V₁ m₁, Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
      RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
      (∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁) ∧
      ∀ Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml),
        (∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) → GoodQRev M sem Qr D σ g → t₀ ∈ σ.pool.dom →
        ∃ (D₁ : Finset 𝔸) (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m₁ ∧ R.Cur V₁ pm ∧
          (x₁, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D₁ ∧
          ∀ q, Sub q m₁ → Sub (R.erase q) g.1 → Sub q f := by
  obtain ⟨n, hn⟩ := h.exitsN
  obtain ⟨B₁, x₁, V₁, m₁, heq, hex, hd, hsub, hend⟩ :=
    RInv.proof_exitsN_avoid9BA F n D c m σ B x V m' hI hn
  exact ⟨B₁, x₁, V₁, m₁, heq, hex, hd, fun q hq hg => (hsub q hq hg).1, hend⟩

variable [Nonempty Fml] {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {m : Mem} {V : RA.View 𝔸}

omit [Nonempty Fml] in
theorem proof_safeD_exits_main {𝒬 : Set (X × Part 𝔸 W Fml)} {p g : Mem}
    (hs : M.SafeDRev sem (fun _ => 𝒬) (fun _ => ∅) D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hj : Join p g m) (hcur : R.Cur V p) {B : Finset 𝔸} {x : X} {V' : RA.View 𝔸} {m' : Mem}
    (hex : RPoolExitsV R.MR (St.init (Tree.forget c), Views.init V) m B x V' m')
    (F : Finset 𝔸) :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (pm r p' m₁ : Mem) (τ : Tok 𝔸 Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧ Join p' g m₁ ∧
      Join pm r p' ∧ V ≤ V₁ ∧ R.Cur V₁ pm ∧ (x₁, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ 𝒬 := by
  obtain ⟨t₀⟩ : Nonempty 𝔸 := inferInstance
  have hI := safeRet_rinv (R := R) (hs.conseq (fun _ _ _ => trivial) fun _ => subset_rfl)
    hj hcur t₀
  -- the pool is good for the postcondition `𝒬` of the main thread
  have hG : GoodQRev M sem (fun t _ => {y : X × Part 𝔸 W Fml | t = t₀ ∧ y ∈ 𝒬}) (insert t₀ D)
      (Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml) : Cfg 𝔸 S W Fml X)
      ((R.erase g, emp) : Part 𝔸 W Fml) := by
    obtain ⟨τ, hF⟩ := hI.rel.whole
    refine ⟨⟨_, hF⟩, fun t c' p' h => ?_⟩
    by_cases ht : t = t₀
    · subst ht
      have h' : some (c, ((R.erase p, emp) : Part 𝔸 W Fml)) = some (c', p') :=
        (FMap.val_single_self _ _).symm.trans h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      exact hs.weaken (Finset.subset_insert _ _) (fun _ _ _ _ hy => ⟨rfl, hy⟩)
        (fun _ _ _ _ h => h.elim)
    · have h' : (FMap.single t₀ (c, ((R.erase p, emp) : Part 𝔸 W Fml))).val t =
          some (c', p') := h
      rw [FMap.val_single_of_ne ht] at h'
      cases h'
  obtain ⟨B₁, x₁, V₁, m₁, heq, hex₁, hd, hsub, hend⟩ := hI.proof_exits_avoid9BA hex F
  obtain ⟨-, pm, f, τ, hjf, hc, hq, hfsub⟩ := hend _ (fun _ _ _ _ _ hy => hy) hG
    (FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
  obtain ⟨r, hr⟩ := hfsub g (hsub g ⟨p, hj⟩ ⟨emp, join_comm (join_emp _)⟩)
    ⟨emp, join_comm (join_emp _)⟩
  obtain ⟨p', hp', hj'⟩ := join_assoc' hjf hr
  exact ⟨B₁, x₁, V₁, pm, r, p', m₁, τ, heq, hd, hj', hp', hex₁.view_le R, hc, hq.2⟩

end RAV

end SSA
