module

public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Closed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

open Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

theorem RInvRuns.proof_not_faultsIn :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X),
      RInvRuns R sem t₀ g D c m σ → ¬ RPoolFaultsIn R.MR n c m
  | 0, _, _, _, _, hI => hI.not_fault
  | n + 1, D, c, m, _, hI => fun h => by
    obtain ⟨B, c', m', hs, hd, hn⟩ := h.avoid R.equivariant D
    obtain ⟨D', σ', hI', -⟩ := hI.forward hs hd
    exact RInvRuns.proof_not_faultsIn n D' c' m' σ' hI' hn

theorem RInvRuns.proof_not_faults {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInvRuns R sem t₀ g D c m σ) : ¬ RPoolFaults R.MR c m := fun h => by
  obtain ⟨n, hn⟩ := h.faultsIn
  exact RInvRuns.proof_not_faultsIn n D c m σ hI hn

theorem RInvRuns.proof_outR_erase {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInvRuns R sem t₀ g D c m σ) :
    (outR R.MR c m).map (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run c.1) (R.erase m) :=
  outR_erase_of_not_faults R hI.proof_not_faults

theorem RDone.proof_good {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {x : X} {V : RA.View 𝔸}
    {m : Mem} (h : RDone R sem g t₀ σ x V m) (hG : GoodQRev M sem Qr D σ g) :
    ∃ (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m ∧ R.Cur V pm ∧
      (x, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f := by
  obtain ⟨pm, f, τ, τz, -, hp, hj, hc, hsub⟩ := h
  exact ⟨pm, f, τ, hj, hc, (hG.safe t₀ _ _ hp).unfold.ret x rfl, hsub⟩

theorem RDone.proof_valid {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {x : X} {V : RA.View 𝔸} {m : Mem}
    (h : RDone R sem g t₀ σ x V m)
    (hv : Valid M sem (Pool.Env.still X g) Post Sp t₀ (D, σ, PUnit.unit)) :
    ∃ (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m ∧ R.Cur V pm ∧
      (x, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Post (D ∪ ∅ ∪ supp (R.erase m)) ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f := by
  obtain ⟨pm, f, τ, τz, hF, hp, hj, hc, hsub⟩ := h
  have hv' := hv.tr (Or.inl (EStep.mk (part := (Pool.Env.still X g).part) (q := PUnit.unit) hF
    (Step.ret hp) (Finset.disjoint_empty_left _)))
  exact ⟨pm, f, τ, hj, hc, (hv'.here.2.out t₀ x _ (FMap.val_insert_self _ _ _)).2, hsub⟩

theorem RInvRuns.proof_done {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInvRuns R sem t₀ g D c m σ)
    (hmain : t₀ ∈ σ.pool.dom) {x : X} (hx : c.1.Done x) :
    RDone R sem g t₀ σ x (c.2.view Thr.main) m := by
  obtain ⟨hR, hC⟩ := hI
  obtain ⟨τz, hF⟩ := hR.whole
  rcases hR.corr.tree Thr.main _ (St.done_iff.1 hx).1 with ⟨c₁, p₁, hp₁, e⟩ | ⟨hnot, -⟩
  · have hp₁' : σ.pool.val t₀ = some (c₁, p₁) := hp₁
    obtain rfl := Tree.forget_eq_ret e.symm
    have hcur := hC.thr t₀ _ p₁ hp₁'
    rw [untid_self] at hcur
    obtain ⟨pm, ⟨f, hf⟩, e, hc⟩ := hcur
    obtain ⟨E, hE, hpE⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hp₁'))
    rw [Cfg.part_thr_of hp₁'] at hpE
    have hfe : R.erase f = E.1 := R.erase_frame (join_comm hf) (by rw [e]; exact hpE.1)
    refine ⟨pm, f, p₁.2, τz, hF, by rw [e]; exact hp₁', join_comm hf, hc, fun q hq hg => ?_⟩
    obtain ⟨r, hr, er⟩ := R.sub_of_erase (m := f) (h := R.erase q)
      (by rw [hfe]; exact hg.trans (sub_env_of_others hE))
    obtain rfl := R.part_unique hq (hr.trans ⟨pm, join_comm hf⟩) er.symm
    exact hr
  · exact (hnot hmain).elim

theorem RInvRuns.proof_exitsN_avoid (F : Finset 𝔸) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X)
      (B : Finset 𝔸) (x : X) (V : RA.View 𝔸) (m' : Mem),
      RInvRuns R sem t₀ g D c m σ → RPoolExitsN9BA R.MR n c m B x V m' →
      ∃ B₁ x₁ V₁ m₁, Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
        RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
        (∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁ ∧ Sub q m') ∧
        (t₀ ∈ σ.pool.dom → ∃ (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X),
          PoolFollows M sem g t₀ D σ D₁ σ₁ ∧ RDone R sem g t₀ σ₁ x₁ V₁ m₁) := by
  intro n
  induction n with
  | zero =>
    intro D c m σ B x V m' hI hn
    cases hn with
    | done hx =>
      exact ⟨∅, x, _, m, rfl, .done hx, Finset.disjoint_empty_left _, fun _ hq _ => ⟨hq, hq⟩,
        fun hmain => ⟨D, σ, .refl, hI.proof_done hmain hx⟩⟩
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
      obtain ⟨D', σ', hI', hk⟩ := hI.forward hs' hdD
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
        fun hmain => by
          obtain ⟨D₁, σ₁, hf, he⟩ := hend (hk.main hmain)
          exact ⟨D₁, σ₁, hk.trans hf, he⟩⟩
      -- the outcome is fixed by `ρ`
      have hfix : ρ • Res.mk (B ∪ B') (x, V, m') = Res.mk (B ∪ B') (x, V, m') :=
        smul_eq_of_fixes_supp fun b hb => by
          rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at hb
          exact hfix' b hb.2.1 (Finset.mem_union_right _ hb.1)
      rw [← hfix, Res.smul_mk, Finset.map_union, ← Res.nu_mk, ← Res.nu_mk]
      exact congrArg (Res.nu (B.map ρ.toEmbedding)) heq

theorem _root_.SSA.Vccc6d3b1.RAV.RInv.proof_exitsN_avoid
    (F : Finset 𝔸) :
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
  intro n D c m σ B x V m' hI hn
  obtain ⟨B₁, x₁, V₁, m₁, heq, hex, hd, hsub, hend⟩ :=
    RInvRuns.proof_exitsN_avoid F n D c m σ B x V m' hI.toRuns hn
  refine ⟨B₁, x₁, V₁, m₁, heq, hex, hd, hsub, fun Qr hm hG hmain => ?_⟩
  obtain ⟨D₁, σ₁, hf, he⟩ := hend hmain
  exact ⟨D₁, he.proof_good (hf.keeps.good Qr hm hG)⟩

theorem RInvRuns.proof_exits_sub {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (hI : RInvRuns R sem t₀ g D c m σ) (h : RPoolExits R.MR c m B x m') {q : Mem} (hq : Sub q m)
    (hg : Sub (R.erase q) g.1) : Sub q m' := by
  obtain ⟨V, hV⟩ := h.exitsV
  obtain ⟨n, hn⟩ := hV.exitsN
  obtain ⟨_, _, _, _, -, -, -, hsub, -⟩ := RInvRuns.proof_exitsN_avoid ∅ n D c m σ B x V m' hI hn
  exact (hsub q hq hg).2

theorem RInvRuns.proof_exits_avoid {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (hI : RInvRuns R sem t₀ g D c m σ) (h : RPoolExitsV R.MR c m B x V m')
    (F : Finset 𝔸) :
    ∃ B₁ x₁ V₁ m₁, Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
      RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
      (∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁) ∧
      (t₀ ∈ σ.pool.dom → ∃ (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X),
        PoolFollows M sem g t₀ D σ D₁ σ₁ ∧ RDone R sem g t₀ σ₁ x₁ V₁ m₁) := by
  obtain ⟨n, hn⟩ := h.exitsN
  obtain ⟨B₁, x₁, V₁, m₁, heq, hex, hd, hsub, hend⟩ :=
    RInvRuns.proof_exitsN_avoid F n D c m σ B x V m' hI hn
  exact ⟨B₁, x₁, V₁, m₁, heq, hex, hd, fun q hq hg => (hsub q hq hg).1, hend⟩

theorem _root_.SSA.Vccc6d3b1.RAV.RInv.proof_exits_avoid
    {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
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
  obtain ⟨B₁, x₁, V₁, m₁, heq, hex, hd, hsub, hend⟩ := hI.toRuns.proof_exits_avoid h F
  refine ⟨B₁, x₁, V₁, m₁, heq, hex, hd, hsub, fun Qr hm hG hmain => ?_⟩
  obtain ⟨D₁, σ₁, hf, he⟩ := hend hmain
  exact ⟨D₁, he.proof_good (hf.keeps.good Qr hm hG)⟩

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {m : Mem} {V : RA.View 𝔸}

theorem proof_validRuns_rinv {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {p g : Mem}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hD : supp (R.erase p) ⊆ D) (hj : Join p g m) (hcur : R.Cur V p) (t₀ : 𝔸) :
    Valid M sem (Pool.Env.still X ((R.erase g, emp) : Part 𝔸 W Fml)) Q (fun _ => ∅) t₀
        (insert t₀ (D ∪ supp (R.erase g)),
          Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml), PUnit.unit) ∧
      RInvRuns R sem t₀ ((R.erase g, emp) : Part 𝔸 W Fml) (insert t₀ (D ∪ supp (R.erase g)))
        (St.init (Tree.forget c), Views.init V) m
        (Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml)) := by
  have hF : FitsAt sem (Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml) : Cfg 𝔸 S W Fml X)
      ((R.erase g, emp) : Part 𝔸 W Fml) (R.erase m, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed ⟨R.erase_join hj, join_emp emp⟩
  have hsup : ∀ w : W, supp (𝔸 := 𝔸) ((w, emp) : Part 𝔸 W Fml) = supp w := fun w => by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hv : Valid M sem (Pool.Env.still X ((R.erase g, emp) : Part 𝔸 W Fml)) Q (fun _ => ∅) t₀
      (insert t₀ (D ∪ supp (R.erase g)),
        Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml), PUnit.unit) :=
    hs.valid R.sc_w1 (E := Pool.Env.still X ((R.erase g, emp) : Part 𝔸 W Fml))
      (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      (start_still
        (by rw [hsup]; exact Finset.subset_union_right.trans (Finset.subset_insert _ _))
        (Finset.mem_insert_self _ _)
        (by rw [hsup]; exact hD.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))))
      (stopOk_empty none) ⟨_, hF⟩
  exact ⟨hv, RInvRuns.init (hv.conseq (fun _ _ _ => trivial) fun _ _ _ => trivial) hF
    (fun a ha => (Finset.notMem_empty a ha).elim) (Finset.mem_insert_self _ _)
    (R.curAt_of_cur ⟨g, join_comm hj⟩ hcur)⟩

theorem proof_validRuns_not_rfaults {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hcur : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget c), Views.init V) m := by
  obtain ⟨t₀⟩ : Nonempty 𝔸 := inferInstance
  obtain ⟨p, ⟨q, hq⟩, rfl, hc⟩ := hcur
  exact (proof_validRuns_rinv hs hh (join_comm hq) hc t₀).2.proof_not_faults

theorem proof_validRuns_outR_erase {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hcur : R.CurAt V h m) :
    (outR R.MR (St.init (Tree.forget c), Views.init V) m).map
        (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run (St.init (Tree.forget c))) (R.erase m) :=
  outR_erase_of_not_faults R (proof_validRuns_not_rfaults hs hh hcur)

theorem proof_validRuns_exits_sub {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {p g : Mem}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hD : supp (R.erase p) ⊆ D) (hj : Join p g m) (hcur : R.Cur V p) {B : Finset 𝔸} {x : X}
    {m' : Mem} (hex : RPoolExits R.MR (St.init (Tree.forget c), Views.init V) m B x m') :
    ∃ p', Join p' g m' := by
  obtain ⟨t₀⟩ : Nonempty 𝔸 := inferInstance
  exact (proof_validRuns_rinv hs hD hj hcur t₀).2.proof_exits_sub hex ⟨p, hj⟩ ⟨emp, join_comm (join_emp _)⟩

theorem proof_validRuns_exits_main {𝒬 : Set (X × Part 𝔸 W Fml)} {p g : Mem}
    (hs : ValidRuns M sem (fun _ => 𝒬) (fun _ => ∅) D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hD : supp (R.erase p) ⊆ D) (hj : Join p g m) (hcur : R.Cur V p) {B : Finset 𝔸} {x : X}
    {V' : RA.View 𝔸} {m' : Mem}
    (hex : RPoolExitsV R.MR (St.init (Tree.forget c), Views.init V) m B x V' m')
    (F : Finset 𝔸) :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (pm r p' m₁ : Mem) (τ : Tok 𝔸 Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧ Join p' g m₁ ∧
      Join pm r p' ∧ V ≤ V₁ ∧ R.Cur V₁ pm ∧ (x₁, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ 𝒬 := by
  obtain ⟨t₀⟩ : Nonempty 𝔸 := inferInstance
  obtain ⟨hv, hI⟩ := proof_validRuns_rinv hs hD hj hcur t₀
  obtain ⟨B₁, x₁, V₁, m₁, heq, hex₁, hd, hsub, hend⟩ := hI.proof_exits_avoid hex F
  obtain ⟨D₁, σ₁, hf, he⟩ := hend (FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
  obtain ⟨pm, f, τ, hjf, hc, hq, hfsub⟩ := he.proof_valid (hf.valid hv)
  obtain ⟨r, hr⟩ := hfsub g (hsub g ⟨p, hj⟩ ⟨emp, join_comm (join_emp _)⟩)
    ⟨emp, join_comm (join_emp _)⟩
  obtain ⟨p', hp', hj'⟩ := join_assoc' hjf hr
  exact ⟨B₁, x₁, V₁, pm, r, p', m₁, τ, heq, hd, hj', hp', hex₁.view_le R, hc, hq⟩

end RAV

end SSA
