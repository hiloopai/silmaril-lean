module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Take

/-!
# Progress after the observer halts

Adapted from Krishnaswami’s `PoolLoopCong6`.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

theorem div_stage (H : Square M sem J J' sd c c' τ)
    (fresh : Freshens M sem J sd c τ) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hd : DivF M sem E F (D, σ.setThr t (Tree.dagger c a) p, q)) (ℓ : ℕ) :
    DivF M sem E F (D_R, σ, q) ∨
      ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
        (p₂ : Part 𝔸 W Fml),
        (sys M sem E).Reach (D_R, σ, q) s₃ ∧ F s₃.2.2 ∧
          BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
          DivF M sem E F (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2) ∧
          ((∀ m, ℓ ≤ m → ∀ b', Tree.rounds c' m b ≠ Tree.ret (Sum.inr b')) →
            ∃ v₁ v₂, (sys M sem E).Reach (D_R, σ, q) v₁ ∧ (sys M sem E).step v₁ v₂ ∧
              (sys M sem E).Reach v₂ s₃) := by
  obtain ⟨g₁, hside⟩ := split_sideD16 hB.thr hB.good.fits
  obtain ⟨u₁, hr, hFu₁, hdiv⟩ := hd
  -- the pool of `c`, up to the state in `F`: a run of the one thread with `m` rounds
  obtain ⟨n, hn⟩ := rounds_prefix H hB hside F hr
  obtain ⟨m, hnm, hℓm⟩ : ∃ m, n ≤ m ∧ ℓ ≤ m := ⟨max n ℓ, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hn m hnm
  have hFx₁ : F x₁.2.2 := by
    have e : x₁.2.2 = u₁.2.2 := hR₁.q_eq
    rw [e]
    exact hFu₁
  have hdJ : (W3r M sem E (Tree.go c)).joined.Div (D₁, τ₁, x₁) :=
    (resume_splitRev H.hW).div hR₁ hdiv
  -- from a state in `F` the gate is open
  have stop : Halted E F := ⟨hmk, hstuck⟩
  have tail := goal_of_div (v := (D₁, τ₁, (x₁, b₁))) stop hFx₁ hdJ
  obtain ⟨U, sub, cases⟩ := transfer H hB fresh hF (.inr stop) hside m (Win.pre hrτ tail)
  have hU := grow H hB sub
  rcases cases with same | ⟨w₁, acc, w₂, hVw, hmv, hTk, rest⟩
  · exact .inl ((goal_div stop same).divF H.hW H.hM (hU.brelR hside m))
  · right
    have hVE := resumeReach hVw
    -- the next pool, from a pool that the run is a reading of
    have hnext : ∀ v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
        BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) v' →
        (sys M sem E).Reach (D_R, σ, q) v' →
        ∃ (a₂ : A) (b₂ : A') (p₂ : Part 𝔸 W Fml),
          w₁.2.1.out.val t = some (Sum.inr b₂, p₂) ∧ F v'.2.2 ∧
          BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ b₂ p₂ ∧
          DivF M sem E F (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) p₂, v'.2.2) := by
      intro v' hBw hrv
      obtain ⟨a₂, b', r', ho, hfl, hq, hBd, hBR, hKg⟩ :=
        take H hU hF hside m hVw hmv hTk hBw hrv
      have hFw : F w₁.2.2.1.2.2 :=
        hfl.elim (loop_flag hmk hstuck hVw (fun h => by cases h)) id
      exact ⟨a₂, b', r', ho, by rw [hq]; exact hFw, hBd, (goal_div stop (rest hKg)).divF H.hW H.hM hBR⟩
    by_cases hℓ : ∀ m', ℓ ≤ m' → ∀ b'', Tree.rounds c' m' b ≠ Tree.ret (Sum.inr b'')
    · have hNR : NoRight t
          (U, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) := by
        refine ⟨hU.tid, fun b'' p' e => ?_, fun b'' p' e => ?_⟩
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
        (fun u b u' h hm => h.emove hm) hVE (hU.brelR hside m) hNR with
        ⟨v₁, v₂, v', h1, h2, h3, hBw⟩ | ⟨v', hr', hBw, hNRw⟩
      · obtain ⟨a₂, b₂, p₂, -, hFv, hBd, hdc⟩ :=
          hnext v' hBw (h1.trans ((Sys.Reach.step h2).trans h3))
        exact ⟨v', w₂.1, a₂, b₂, p₂, h1.trans ((Sys.Reach.step h2).trans h3), hFv, hBd, hdc,
          fun _ => ⟨v₁, v₂, h1, h2, h3⟩⟩
      · obtain ⟨a₂, b₂, p₂, ho, -⟩ := hnext v' hBw hr'
        exact (hNRw.2.2 b₂ p₂ ho).elim
    · obtain ⟨v', hr', hBw⟩ := (resume_merge H.hW H.hM).reach (hU.brelR hside m) hVE
      obtain ⟨a₂, b₂, p₂, -, hFv, hBd, hdc⟩ := hnext v' hBw hr'
      exact ⟨v', w₂.1, a₂, b₂, p₂, hr', hFv, hBd, hdc, fun h => absurd h hℓ⟩

theorem divF_loop (H : Square M sem J J' sd c c' τ)
    (fresh : Freshens M sem J sd c τ) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hd : DivF M sem E F (D, σ.setThr t (Tree.dagger c a) p, q)) :
    DivF M sem E F (D_R, σ, q) := by
  -- the first stage ends in `F`
  rcases div_stage H fresh hF hmk hstuck hB hd 0 with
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
      (sys M sem E).SReach s s₃ ∧ BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
        DivF M sem E F (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2)),
    ⟨hFs₀, Or.inr ⟨s₀, _, _, _, _, Relation.ReflTransGen.refl, hB₀, hd₀⟩⟩, ?_⟩
  have hdiv : ∀ s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q, F s.2.2 → (sys M sem E).Div s →
      (sys M sem E).bot s ∨ ∃ s', (sys M sem E).step s s' ∧ F s'.2.2 ∧
        ((sys M sem E).Div s' ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
      (p₂ : Part 𝔸 W Fml),
      (sys M sem E).SReach s' s₃ ∧ BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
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
        rcases div_stage H fresh hF hmk hstuck hB₂ hd₂ ℓ with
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

theorem divAt_loop (H : Square M sem J J' sd c c' τ)
    (fresh : Freshens M sem J sd c τ) {T : Tbl 𝔸 W Fml}
    {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : τ a = b) (hmL : (a, p) ∈ Machine.namesPost J D) (hmR : (b, p) ∈ J' D)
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
  have HD : Square M sem J J' D c c' τ :=
    ⟨H.toUnifHypRev.mono hsd, fun π hπ => H.stable π (fun k hk => hπ k (hsd hk)),
      fun V a p h => H.round V a p (hsd.trans h)⟩
  have freshD : Freshens M sem J D c τ := by
    intro x p hx V hV
    obtain ⟨R, y, hR, hy, e, sy, le⟩ := fresh x p hx V
      ((Finset.union_subset_union_left (Finset.union_subset_union_left hsd)).trans hV)
    exact ⟨R, y, hR, hy, e, sy.trans (Finset.union_subset_union_left
      (Finset.union_subset_union_left (Finset.union_subset_union_left hsd))), le⟩
  have hKh : Start (E.halt Hh) D T t p o (q, bh) :=
    ⟨hK.env.halt hH, hK.id, hK.tbl, hK.part, hK.tok,
      fun π hπ => Prod.ext (hK.state π hπ) rfl⟩
  have hB := start (E := E.halt Hh) (q := (q, bh)) HD (Finset.Subset.refl D) ha hb heq hmL
    hmR hKh hF
  obtain ⟨⟨D'', σ'', q₁, b₁⟩, hr', ⟨hb₁, π, hπ, hq₁⟩, hd''⟩ :=
    divF_loop (E := E.halt Hh) HD freshD (F := fun x => x.2 = true ∧ Hh x.1)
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

end Proofs

end SSA.Pool.UniformSwap
