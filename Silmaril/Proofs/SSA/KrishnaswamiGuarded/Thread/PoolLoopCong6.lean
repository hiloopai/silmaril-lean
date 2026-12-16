module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong5.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong6.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

section Stage

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p : Part 𝔸 W Fml}

theorem proof_bdry_div_stage_via_sound (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hd : DivF M sem E F (D, σ.setThr t (Tree.dagger c a) p, q)) (ℓ : ℕ) :
    DivF M sem E F (D_R, σ, q) ∨
      ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
        (p₂ : Part 𝔸 W Fml),
        (sys M sem E).Reach (D_R, σ, q) s₃ ∧ F s₃.2.2 ∧
          BdrySound M sem E JL JR sd c' lam rho t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
          DivF M sem E F (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2) ∧
          ((∀ m, ℓ ≤ m → ∀ b', Tree.rounds c' m b ≠ Tree.ret (Sum.inr b')) →
            ∃ v₁ v₂, (sys M sem E).Reach (D_R, σ, q) v₁ ∧ (sys M sem E).step v₁ v₂ ∧
              (sys M sem E).Reach v₂ s₃) := by
  obtain ⟨g₁, hside⟩ := split_sideD16 hB.thr hB.fits
  obtain ⟨u₁, hr, hFu₁, hdiv⟩ := hd
  -- the pool of `c`, up to the state in `F`: a run of the one thread with `m` rounds
  obtain ⟨n, hn⟩ := hB.prefix H hside F false hr
  obtain ⟨m, hnm, hℓm⟩ : ∃ m, n ≤ m ∧ ℓ ≤ m := ⟨max n ℓ, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hn m hnm
  have hFx₁ : F x₁.2.2 := by
    have e : x₁.2.2 = u₁.2.2 := hR₁.q_eq
    rw [e]
    exact hFu₁
  have hdJ : (W3r M sem E (Tree.go c)).joined.Div (D₁, τ₁, x₁) :=
    (resume_split_sound H.hW).div hR₁ hdiv
  -- from a state in `F` the gate is open
  have hG := gate_of_ok (M := M) (sem := sem) (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (fun u u' ho h => resume_keep hstuck ho h)
  have hX := hB.transfer H hF hside m false
  have hA := guess_agree (M := M) (sem := sem) (E := E)
    (Rs := fun z : Y ⊕ A' => GoesD16 K₀ c lam (Sum.map id rho z)) (d := Tree.go c')
    (fun y r u h => h) F (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
  have hGone := guess_sim_goneD16 (M := M) (sem := sem) (E := E)
    (Rs := fun z : Y ⊕ A' => GoesD16 K₀ c lam (Sum.map id rho z)) (d := Tree.go c')
    (fun y r u h => h) F (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2) t
  -- the one thread with `m` rounds of `c'` goes on as the pool of `c'`, or a result on the right is taken
  have key : FutJ M sem E (Tree.go c') F
        (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) ∨
      ∃ (w₁ w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)) (acc : Bool),
        (sys M sem (E.loop M sem c' F)).Reach
          (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), false))
          w₁ ∧
        (sys M sem (E.loopRD16 M sem K₀ c lam rho F)).move w₁ acc w₂ ∧
        Take E (fun z : Y ⊕ A' => GoesD16 K₀ c lam (Sum.map id rho z))
          (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2) w₁ acc w₂ ∧
        (KeptRev M sem t (fun _ => ∅) w₂.1 w₂.2.1 w₂.2.2.1.2.1 →
          FutJ M sem E (Tree.go c') F (w₂.1, w₂.2.1, w₂.2.2.1)) := by
    rcases Sys3.div_cases (fun v => F v.2.2.2.2) hdJ with
      ⟨s', hs, hdiv'⟩ | ⟨s', hs, hbot⟩ | hinfB
    · -- the first pool diverges
      obtain ⟨_, hg, hok', b', rfl⟩ := hG.reach ⟨hFx₁, b₁, rfl⟩ (reach_resume_iff.2 hs.reach)
      have hdG := hG.div ⟨hok', b', rfl⟩ (div_resume_iff.2 hdiv')
      obtain ⟨v', hr₂, hq₂, hd₂⟩ := hX.divAt _ (hrτ.trans hg) hdG
      have hFv : F v'.2.2.1.2.2 := by
        rw [hq₂]
        exact hok'
      rcases hA.reach hr₂ with hV | ⟨w₁, acc, w₂, hVw, hmv, hTk, hUe⟩
      · exact Or.inl (futJ_of_reach hV (futJ_of_div (hA.div hd₂) hFv))
      · refine Or.inr ⟨w₁, w₂, acc, hVw, hmv, hTk, fun hKg => ?_⟩
        obtain ⟨_, hVe, rfl, -⟩ := hGone.reach ⟨rfl, hKg⟩ hUe
        exact futJ_of_reach hVe (futJ_of_div (hA.div hd₂) hFv)
    · -- a thread that goes on is at `⊥`
      obtain ⟨_, hg, hok', b', rfl⟩ := hG.reach ⟨hFx₁, b₁, rfl⟩ (reach_resume_iff.2 hs.reach)
      obtain ⟨v', hr₂, hq₂⟩ := hX.covers _ (hrτ.trans hg)
      have hFv : F v'.2.2.1.2.2 := by
        rw [hq₂]
        exact hok'
      have hbv : v'.2.2.1.1.AtBot := by
        rw [hq₂]
        exact hbot
      rcases hA.reach hr₂ with hV | ⟨w₁, acc, w₂, hVw, hmv, hTk, hUe⟩
      · exact Or.inl (futJ_of_reach hV (futJ_of_bot hbv hFv))
      · refine Or.inr ⟨w₁, w₂, acc, hVw, hmv, hTk, fun hKg => ?_⟩
        obtain ⟨_, hVe, rfl, -⟩ := hGone.reach ⟨rfl, hKg⟩ hUe
        exact futJ_of_reach hVe (futJ_of_bot hbv hFv)
    · -- the threads that go on step for ever
      have hiA := Sys3.inf_apart_of_infB (w3r_keep (M := M) (sem := sem) (d := Tree.go c) F)
        hFx₁ hinfB
      have hiG := hG.inf ⟨hFx₁, b₁, rfl⟩ (inf_resume_iff.2 hiA)
      have hi' := hX.infs (Sys.Inf.of_reach hrτ hiG)
      rcases hA.inf hi' with hV | ⟨w₁, acc, w₂, hVw, hmv, hTk, hUi⟩
      · exact Or.inl (futJ_of_inf hmk hstuck hV)
      · exact Or.inr ⟨w₁, w₂, acc, hVw, hmv, hTk, fun hKg =>
          futJ_of_inf hmk hstuck (hGone.inf ⟨rfl, hKg⟩ hUi)⟩
  rcases key with hfut | ⟨w₁, w₂, acc, hVw, hmv, hTk, hfut⟩
  · exact Or.inl (hfut.divF H.hW H.hM (hB.brelR hside m))
  · right
    have hVE : (W3r M sem E (Tree.go c')).joined.Reach
        (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), (σ.sansD16 t, g₁, q))
        (w₁.1, w₁.2.1, w₁.2.2.1) := by
      obtain ⟨_, h, rfl⟩ := (gate_sim (M := M) (sem := sem)
        (E₀ := E.resume M sem (Tree.go c') F)
        (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).reach rfl hVw
      exact reach_resume_iff.1 h
    -- the next pool, from a pool that the run is a reading of
    have hnext : ∀ v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
        BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) v' →
        (sys M sem E).Reach (D_R, σ, q) v' →
        ∃ (a₂ : A) (b₂ : A') (p₂ : Part 𝔸 W Fml),
          w₁.2.1.out.val t = some (Sum.inr b₂, p₂) ∧ F v'.2.2 ∧
          BdrySound M sem E JL JR sd c' lam rho t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ b₂ p₂ ∧
          DivF M sem E F (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) p₂, v'.2.2) := by
      intro v' hBw hrv
      obtain ⟨a₂, b', r', ho, hfl, hq, hBd, hBR, hKg⟩ :=
        hB.take H hF hside m hVw hmv hTk hBw hrv
      have hFw : F w₁.2.2.1.2.2 :=
        hfl.elim (loop_flag hmk hstuck hVw (fun h => by cases h)) id
      exact ⟨a₂, b', r', ho, by rw [hq]; exact hFw, hBd, (hfut hKg).divF H.hW H.hM hBR⟩
    by_cases hℓ : ∀ m', ℓ ≤ m' → ∀ b'', Tree.rounds c' m' b ≠ Tree.ret (Sum.inr b'')
    · have hNR : NoRight t
          (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) := by
        refine ⟨hB.tid, fun b'' p' e => ?_, fun b'' p' e => ?_⟩
        · rw [show (Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t)).pool.val t =
            some (Tree.rounds c' m b, p) from FMap.val_single_self _ _] at e
          exact hℓ m hℓm b'' (congrArg Prod.fst (Option.some.inj e))
        · have hs : t ∈ (Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t)).out.dom :=
            FMap.mem_dom_of_eq_some e
          rw [Cfg.one_outD16] at hs
          exact absurd hs (Finset.notMem_empty _)
      rcases (resume_merge H.hW H.hM).reach_step (NoRight t)
        (fun u u' h hs hμ => by
          rcases hs with ha | hb
          · exact h.estep ha hμ
          · exact h.emove hb)
        (fun u b u' h hm => h.emove hm) hVE (hB.brelR hside m) hNR with
        ⟨v₁, v₂, v', h1, h2, h3, hBw⟩ | ⟨v', hr', hBw, hNRw⟩
      · obtain ⟨a₂, b₂, p₂, -, hFv, hBd, hdc⟩ :=
          hnext v' hBw (h1.trans ((Sys.Reach.step h2).trans h3))
        exact ⟨v', w₂.1, a₂, b₂, p₂, h1.trans ((Sys.Reach.step h2).trans h3), hFv, hBd, hdc,
          fun _ => ⟨v₁, v₂, h1, h2, h3⟩⟩
      · obtain ⟨a₂, b₂, p₂, ho, -⟩ := hnext v' hBw hr'
        exact (hNRw.2.2 b₂ p₂ ho).elim
    · obtain ⟨v', hr', hBw⟩ := (resume_merge H.hW H.hM).reach (hB.brelR hside m) hVE
      obtain ⟨a₂, b₂, p₂, -, hFv, hBd, hdc⟩ := hnext v' hBw hr'
      exact ⟨v', w₂.1, a₂, b₂, p₂, hr', hFv, hBd, hdc, fun h => absurd h hℓ⟩

theorem proof_divF_loop_via_sound (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hd : DivF M sem E F (D, σ.setThr t (Tree.dagger c a) p, q)) :
    DivF M sem E F (D_R, σ, q) := by
  -- the first stage ends in `F`
  rcases proof_bdry_div_stage_via_sound H hF hmk hstuck hB hd 0 with
    h | ⟨s₀, D₀, a₀, b₀, p₀, hr₀, hFs₀, hB₀, hd₀, -⟩
  · exact h
  refine ⟨s₀, hr₀, hFs₀, ?_⟩
  have hstepF : ∀ {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}, (sys M sem E).step s s' →
      F s.2.2 → F s'.2.2 := fun {s s'} hst hFs => by
    rw [sreach_env (Relation.ReflTransGen.single hst)]
    exact hFs
  -- from then on each stage has a step
  refine ⟨fun s => F s.2.2 ∧ ((sys M sem E).Div s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
      (p₂ : Part 𝔸 W Fml),
      (sys M sem E).SReach s s₃ ∧ BdrySound M sem E JL JR sd c' lam rho t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
        DivF M sem E F (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2)),
    ⟨hFs₀, Or.inr ⟨s₀, _, _, _, _, Relation.ReflTransGen.refl, hB₀, hd₀⟩⟩, ?_⟩
  have hdiv : ∀ s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q, F s.2.2 → (sys M sem E).Div s →
      (sys M sem E).bot s ∨ ∃ s', (sys M sem E).step s s' ∧ F s'.2.2 ∧
        ((sys M sem E).Div s' ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
      (p₂ : Part 𝔸 W Fml),
      (sys M sem E).SReach s' s₃ ∧ BdrySound M sem E JL JR sd c' lam rho t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
        DivF M sem E F (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2)) := fun s hFs hs => by
    rcases hs.unfold with hb | ⟨s', hst, hd'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨s', hst, hstepF hst hFs, Or.inl hd'⟩
  rintro s ⟨hFs, hs | ⟨s₃, D₂, a₂, b₂, p₂, hsr, hB₂, hd₂⟩⟩
  · exact hdiv s hFs hs
  · rcases Relation.ReflTransGen.cases_head hsr with rfl | ⟨s', hst, hsr'⟩
    · -- the thread is about to start a round
      by_cases hbot : Tree.dagger c' b₂ = ⊥
      · left
        have h := hB₂.thr
        rw [hbot] at h
        exact ⟨t, p₂, h⟩
      · obtain ⟨ℓ, hℓ⟩ := Tree.rounds_ne_ret_inr hbot
        rcases proof_bdry_div_stage_via_sound H hF hmk hstuck hB₂ hd₂ ℓ with
          hdv | ⟨s₃', D₃, a₃, b₃, p₃, -, -, hB₃, hd₃, hprog⟩
        · exact hdiv s hFs (DivF.div (u := s) hstuck hdv hFs)
        · obtain ⟨v₁, v₂, h1, h2, h3⟩ := hprog hℓ
          obtain ⟨hs1, hFv₁⟩ := sreach_of_stuck (u := s) hstuck h1 hFs
          have hFv₂ : F v₂.2.2 := hstepF h2 hFv₁
          obtain ⟨hs3, -⟩ := sreach_of_stuck hstuck h3 hFv₂
          rcases Relation.ReflTransGen.cases_head hs1 with rfl | ⟨s', hst, hrest⟩
          · exact Or.inr ⟨v₂, h2, hFv₂, Or.inr ⟨s₃', _, _, _, _, hs3, hB₃, hd₃⟩⟩
          · exact Or.inr ⟨s', hst, hstepF hst hFs,
              Or.inr ⟨s₃', _, _, _, _, (hrest.tail h2).trans hs3, hB₃, hd₃⟩⟩
    · exact Or.inr ⟨s', hst, hstepF hst hFs, Or.inr ⟨s₃, _, _, _, _, hsr', hB₂, hd₂⟩⟩

theorem proof_divAt_loop_via_sound (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml}
    {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q q' := by
  obtain ⟨D', σ', hr, hd'⟩ := hd
  -- beside `E`, which may halt at `q'`, renamed
  let Hh : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ q₁ = π • q'
  have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q₁, Hh q₁ → Hh (π • q₁) := by
    rintro π hπ _ ⟨ρ, hρ, rfl⟩
    exact ⟨π * ρ, fun a ha => by
      rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
  have hHq' : Hh q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
  obtain ⟨bh, hbh, hr₀⟩ := halt_reach (H := Hh) hr hHq'
  have hd₀ : (sys M sem (E.halt Hh)).Div (D', σ', (q', true)) := halt_div true hd'
  have HD : LoopHypFin M sem JL JR K₀ D c c' lam rho := H.mono hsd
  have hKh : Start (E.halt Hh) D T t p o (q, bh) :=
    ⟨hK.env.halt hH, hK.id, hK.tbl, hK.part, hK.tok,
      fun π hπ => Prod.ext (hK.state π hπ) rfl⟩
  have hB := BdrySound.start (E := E.halt Hh) (q := (q, bh)) HD (Finset.Subset.refl D) ha hb heq hmL
    hmR hKh hF
  obtain ⟨⟨D'', σ'', q₁, b₁⟩, hr', ⟨hb₁, π, hπ, hq₁⟩, hd''⟩ :=
    proof_divF_loop_via_sound (E := E.halt Hh) HD (F := fun x => x.2 = true ∧ Hh x.1)
      (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩)
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hB (by
        rw [Cfg.setThr_oneD16]
        exact ⟨_, hr₀, ⟨rfl, hHq'⟩, hd₀⟩)
  have hq₁' : q₁ = π • q' := hq₁
  subst hq₁'
  obtain ⟨_, hr'', rfl⟩ := (halt_sim Hh).reach
    (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
  have hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' b) p :=
    Machine.SafeDRev.dagger H.hcs' H.hc' hsd hb hmR
  exact DivAt.rename H.hE H.hsem (hK.known hs'.supports) hπ
    ⟨D'', σ'', hr'', (halt_sim Hh).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd''⟩

end Stage

section Congruence

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

theorem LoopHypFin.proof_same (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c a) (c' a) p) :
    LoopHypFin M sem J J Set.univ sd c c' id id where
  hW := hW
  hM := hM
  hE := hE
  hI := hI
  hsem := hsem
  hJ := hJ
  hJ' := hJ
  hcs := hcs
  hcs' := hcs'
  hlam := fun _ _ _ => rfl
  hrho := fun _ _ _ => rfl
  hc := hc
  hc' := hc'
  hK := fun _ _ _ _ _ => trivial
  hJK := fun _ _ _ => trivial
  hN := fun _ _ _ => Finset.subset_union_right.trans Finset.subset_union_left
  hKJ := fun D a b p _ _ hb heq _ _ => by
    obtain rfl : a = b := heq
    exact hb
  hle := fun n D a b p hD ha _ heq hm _ => by
    obtain rfl : a = b := heq
    rw [Tree.bind_rmap_id, Tree.bind_rmap_id]
    exact LeRev.rounds hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hD ha hm
  hfin := fun D a b p hD ha _ heq hm _ => by
    obtain rfl : a = b := heq
    exact showsFin_daggerRev hW hM hE hI hsem hJ hcs hcs' hc hc' hle hD ha hm

end Congruence

end Pool

end SSA
