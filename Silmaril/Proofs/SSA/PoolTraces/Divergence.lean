module

public import Silmaril.Proofs.SSA.PoolTraces.Productive

/-! Adapt the halted-environment proof of divergence to a changing set of
recursive threads. Each stage after halting produces a step or bottom.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolLoopCong6`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Inv 𝔸 W Fml Y A} {s₀ sd : Finset 𝔸}
  {c c' : A → Tr 𝔸 Fml S (Y ⊕ A)} {t : 𝔸}

variable {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : OpenCfg 𝔸 S W Fml Y A}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {σc ρ' : Cfg 𝔸 S W Fml Y} {qc : E.Q} {a : A}

theorem divStage (H : Progress M sem J s₀ sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) (ℓ : ℕ) :
    DivF M sem E F u' ∨
      ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
        (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₃ ∧ F s₃.2.2 ∧
          Boundary M sem E J sd c c' s₃ D₂ σ₁₂ x₂ σc₂ qc₂ ρ'₂ ∧
          DivF M sem E F (D₂, σc₂, qc₂) ∧
          ((∀ m, ℓ ≤ m → Ready (D, mapLive (unroll c' m) σ₁, x)) →
            ∃ v₁ v₂, (sys M sem E).Reach u' v₁ ∧ (sys M sem E).step v₁ v₂ ∧
              (sys M sem E).Reach v₂ s₃) := by
  obtain ⟨u₁, hr, hFu₁, hdiv⟩ := hd
  -- the pool of `c`, up to the state in `F`: a run of the first pool with `m` rounds
  obtain ⟨n, hn⟩ := hB.prefix H F false hr
  obtain ⟨m, hnm, hℓm⟩ : ∃ m, n ≤ m ∧ ℓ ≤ m := ⟨max n ℓ, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hn m hnm
  have hFx₁ : F x₁.2.2 := by
    have e : x₁.2.2 = u₁.2.2 := hR₁.q_eq
    rw [e]
    exact hFu₁
  have hdJ : (W3r M sem E (Tree.go c)).joined.Div (D₁, τ₁, x₁) :=
    (resume_split H.hW).div hR₁ hdiv
  -- from a state in `F` the gate is open
  have hG := gate_of_ok (M := M) (sem := sem) (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (fun u u' ho h => resume_keep hstuck ho h)
  have hA := gate_agree (M := M) (sem := sem) (E := E) (d := Tree.go c) (d' := Tree.go c')
    (fun _ => rfl) F (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
  -- the first pool with `m` rounds of `c'` goes on as the pool of `c'`, or a result on the right is taken
  have key : FutJ M sem E (Tree.go c') F (D, mapLive (unroll c' m) σ₁, x) ∨
      ∃ (Dw : Finset 𝔸) (σw : Cfg 𝔸 S W Fml (Y ⊕ A))
        (xw : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (bw : Bool),
        (sys M sem (E.loop M sem c F)).Reach
          (D, mapLive (unroll c' m) σ₁, (x, false)) (Dw, σw, (xw, bw)) ∧
        (sys M sem ((E.resume M sem (Tree.go c') F).gate
          fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).Reach
          (D, mapLive (unroll c' m) σ₁, (x, false)) (Dw, σw, (xw, bw)) ∧
        Taken (A := A) (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
          (Dw, σw, (xw, bw)) ∧
        FutJ M sem E (Tree.go c) F (Dw, σw, xw) := by
    rcases Sys3.div_cases (fun v => F v.2.2.2.2) hdJ with
      ⟨s', hs, hdiv'⟩ | ⟨s', hs, hbot⟩ | hinfB
    · -- the first pool diverges
      obtain ⟨_, hg, hok', b', rfl⟩ := hG.reach ⟨hFx₁, b₁, rfl⟩ (reach_resume_iff.2 hs.reach)
      have hdG := hG.div ⟨hok', b', rfl⟩ (div_resume_iff.2 hdiv')
      obtain ⟨D₂, σ₂, hr₂, hd₂⟩ := (hB.poolLe H hF m false).divAt _ ⟨_, _, hrτ.trans hg, hdG⟩
      rcases hA.reach hr₂ with hV | ⟨⟨Dw, σw, xw, bw⟩, hUw, hVw, hTk, hUe⟩
      · rcases hA.div hd₂ with hVd | ⟨⟨Dw, σw, xw, bw⟩, hUs, hVs, hTk, hUd⟩
        · exact Or.inl (futJ_of_reach hV (futJ_of_div hVd hok'))
        · have henv := sreach_env hUs
          have hx : xw = s'.2.2 := congrArg Prod.fst henv
          refine Or.inr ⟨Dw, σw, xw, bw, hr₂.trans hUs.reach, hV.trans hVs.reach, hTk,
            futJ_of_div hUd ?_⟩
          show F xw.2.2
          rw [hx]
          exact hok'
      · exact Or.inr ⟨Dw, σw, xw, bw, hUw, hVw, hTk, futJ_of_reach hUe (futJ_of_div hd₂ hok')⟩
    · -- a thread that goes on is at `⊥`
      obtain ⟨_, hg, hok', b', rfl⟩ := hG.reach ⟨hFx₁, b₁, rfl⟩ (reach_resume_iff.2 hs.reach)
      obtain ⟨D₂, σ₂, hr₂⟩ := (hB.poolLe H hF m false).covers _ ⟨_, _, hrτ.trans hg⟩
      rcases hA.reach hr₂ with hV | ⟨⟨Dw, σw, xw, bw⟩, hUw, hVw, hTk, hUe⟩
      · exact Or.inl (futJ_of_reach hV (futJ_of_bot hbot hok'))
      · exact Or.inr ⟨Dw, σw, xw, bw, hUw, hVw, hTk, futJ_of_reach hUe (futJ_of_bot hbot hok')⟩
    · -- the threads that go on step for ever
      have hiA := Sys3.inf_apart_of_infB (w3r_keep (M := M) (sem := sem) (d := Tree.go c) F)
        hFx₁ hinfB
      have hiG := hG.inf ⟨hFx₁, b₁, rfl⟩ (inf_resume_iff.2 hiA)
      have hi' := (hB.poolLe H hF m false).infs (Sys.Inf.of_reach hrτ hiG)
      rcases hA.inf hi' with hV | ⟨⟨Dw, σw, xw, bw⟩, hUw, hVw, hTk, hUi⟩
      · exact Or.inl (futJ_of_inf hmk hstuck hV)
      · exact Or.inr ⟨Dw, σw, xw, bw, hUw, hVw, hTk, futJ_of_inf hmk hstuck hUi⟩
  rcases key with hfut | ⟨Dw, σw, xw, bw, hUw, hVw, ⟨hfl, s, a', r', ho⟩, hfut⟩
  · exact Or.inl (hfut.divF H.hW H.hM (hB.right_brel m))
  · right
    have hFw : F xw.2.2 := by
      rcases hfl with hb | hb
      · exact loop_flag hmk hstuck hUw (fun h => by cases h) hb
      · exact hb
    obtain ⟨Dc, σc₀, qc₀, hDDc, hDc, hK₀, hBc, hnext⟩ := hB.next H hF m hUw
    have hdc : DivF M sem E F (Dw, σc₀, qc₀) :=
      (hfut.divF H.hW H.hM hBc).more H.hW H.hE H.hsem hF hK₀ (hB.base.trans hDDc) hDc
    have hVE : (W3r M sem E (Tree.go c')).joined.Reach
        (D, mapLive (unroll c' m) σ₁, x) (Dw, σw, xw) := by
      obtain ⟨_, h, rfl⟩ := (gate_sim (M := M) (sem := sem)
        (E₀ := E.resume M sem (Tree.go c') F)
        (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).reach rfl hVw
      exact reach_resume_iff.1 h
    by_cases hℓ : ∀ n, ℓ ≤ n → Ready (D, mapLive (unroll c' n) σ₁, x)
    · have hNR := hℓ m hℓm
      rcases (resume_merge H.hW H.hM).reach_step Ready
        (fun u u' h hs hμ => by
          rcases hs with ha | hb
          · exact h.estep ha hμ
          · exact h.emove hb)
        (fun u b u' h hm => h.emove hm) hVE (hB.right_brel m) hNR with
        ⟨v₁, v₂, v', h1, h2, h3, hBw⟩ | ⟨v', -, -, hNRw⟩
      · obtain ⟨τ, ρ'₀, hBd⟩ := hnext v' hBw
        exact ⟨v', Dw, _, xw, σc₀, qc₀, ρ'₀, h1.trans ((Sys.Reach.step h2).trans h3),
          by rw [hBw.q_eq]; exact hFw, hBd, hdc, fun _ => ⟨v₁, v₂, h1, h2, h3⟩⟩
      · exact ((hNRw s (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ho))).2.2 a' r' ho).elim
    · obtain ⟨v', hr', hBw⟩ := (resume_merge H.hW H.hM).reach (hB.right_brel m) hVE
      obtain ⟨τ, ρ'₀, hBd⟩ := hnext v' hBw
      exact ⟨v', Dw, _, xw, σc₀, qc₀, ρ'₀, hr', by rw [hBw.q_eq]; exact hFw, hBd, hdc,
        fun h => absurd h hℓ⟩

/-- **The divergences, beside an environment with no marked move and a set `F` of states with no
move.**  Where the thread is about to start a round and the pool of the loop of `c` comes to a state in
`F` and then diverges, so does the pool of the loop of `c'`. -/
theorem divStages (H : Progress M sem J s₀ sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) : DivF M sem E F u' := by
  -- the first stage ends in `F`
  rcases divStage H hF hmk hstuck hB hd 0 with
    h | ⟨s₀, D₀, σ₁₀, x₀, σc₀, qc₀, ρ'₀, hr₀, hFs₀, hB₀, hd₀, -⟩
  · exact h
  refine ⟨s₀, hr₀, hFs₀, ?_⟩
  have hstepF : ∀ {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}, (sys M sem E).step s s' →
      F s.2.2 → F s'.2.2 := fun {s s'} hst hFs => by
    rw [sreach_env (Relation.ReflTransGen.single hst)]
    exact hFs
  -- from then on each stage has a step
  refine ⟨fun s => F s.2.2 ∧ ((sys M sem E).Div s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A))
      (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
      (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
      (sys M sem E).SReach s s₃ ∧ Boundary M sem E J sd c c' s₃ D₂ σ₁₂ x₂ σc₂ qc₂ ρ'₂ ∧
        DivF M sem E F (D₂, σc₂, qc₂)),
    ⟨hFs₀, Or.inr ⟨s₀, _, _, _, _, _, _, Relation.ReflTransGen.refl, hB₀, hd₀⟩⟩, ?_⟩
  have hdiv : ∀ s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q, F s.2.2 → (sys M sem E).Div s →
      (sys M sem E).bot s ∨ ∃ s', (sys M sem E).step s s' ∧ F s'.2.2 ∧
        ((sys M sem E).Div s' ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A))
      (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
      (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
      (sys M sem E).SReach s' s₃ ∧ Boundary M sem E J sd c c' s₃ D₂ σ₁₂ x₂ σc₂ qc₂ ρ'₂ ∧
        DivF M sem E F (D₂, σc₂, qc₂)) := fun s hFs hs => by
    rcases hs.unfold with hb | ⟨s', hst, hd'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨s', hst, hstepF hst hFs, Or.inl hd'⟩
  rintro s ⟨hFs, hs | ⟨s₃, D₂, σ₁₂, x₂, σc₂, qc₂, ρ'₂, hsr, hB₂, hd₂⟩⟩
  · exact hdiv s hFs hs
  · rcases Relation.ReflTransGen.cases_head hsr with rfl | ⟨s', hst, hsr'⟩
    · -- the thread is about to start a round
      by_cases hbot : (sys M sem E).bot s
      · exact Or.inl hbot
      · obtain ⟨ℓ, hℓ⟩ := hB₂.ready hbot
        rcases divStage H hF hmk hstuck hB₂ hd₂ ℓ with
          hdv | ⟨s₃', D₃, σ₁₃, x₃, σc₃, qc₃, ρ'₃, -, -, hB₃, hd₃, hprog⟩
        · exact hdiv s hFs (hdv.div hstuck hFs)
        · obtain ⟨v₁, v₂, h1, h2, h3⟩ := hprog hℓ
          obtain ⟨hs1, hFv₁⟩ := sreach_of_stuck hstuck h1 hFs
          have hFv₂ : F v₂.2.2 := hstepF h2 hFv₁
          obtain ⟨hs3, -⟩ := sreach_of_stuck hstuck h3 hFv₂
          rcases Relation.ReflTransGen.cases_head hs1 with rfl | ⟨s', hst, hrest⟩
          · exact Or.inr ⟨v₂, h2, hFv₂, Or.inr ⟨s₃', _, _, _, _, _, _, hs3, hB₃, hd₃⟩⟩
          · exact Or.inr ⟨s', hst, hstepF hst hFs,
              Or.inr ⟨s₃', _, _, _, _, _, _, (hrest.tail h2).trans hs3, hB₃, hd₃⟩⟩
    · exact Or.inr ⟨s', hst, hstepF hst hFs,
        Or.inr ⟨s₃, _, _, _, _, _, _, hsr', hB₂, hd₂⟩⟩

/-- **(P4), loops, the divergences.**  With the hypotheses of the congruence, if the pool of the one
thread `c† a`, at a part of the invariant, diverges at a state of an environment with names, so does the
pool of `c'† a`. -/
theorem divergentContexts (H : Progress M sem J s₀ sd c c') {p : Part 𝔸 W Fml} {q : E.Q}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) {Sp : Stops 𝔸 W Fml}
    (hm : (windows M sem J).ok Sp D (Tree.ret (.inr a)) p)
    (hSp : StopOk sem Sp o) (hmon : Monotone Sp)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q q' := by
  obtain ⟨D', σ', hr, hd'⟩ := hd
  -- beside `E`, which may halt at `q'`, renamed
  let Hh : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ q₁ = π • q'
  have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q₁, Hh q₁ → Hh (π • q₁) := by
    rintro π hπ _ ⟨ρ, hρ, rfl⟩
    exact ⟨π * ρ, fun a ha => by
      rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
  have hHq' : Hh q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
  obtain ⟨b, hb, hr₀⟩ := halt_reach (H := Hh) hr hHq'
  have hd₀ : (sys M sem (E.halt Hh)).Div (D', σ', (q', true)) := halt_div true hd'
  have HD : Progress M sem J s₀ D c c' := ⟨H.toLaws, H.recurs, H.base.trans hsd⟩
  have hKh : Start (E.halt Hh) D T t p o (q, b) :=
    ⟨hK.env.halt hH, hK.id, hK.tbl, hK.part, hK.tok,
      fun π hπ => Prod.ext (hK.state π hπ) rfl⟩
  obtain ⟨σ₁, x, ρ', hB⟩ := Boundary.start (E := E.halt Hh) (q := (q, b)) HD
    (Finset.Subset.refl D) ha hm hSp hmon hKh hF
  obtain ⟨⟨D'', σ'', q₁, b₁⟩, hr', ⟨hb₁, π, hπ, hq₁⟩, hd''⟩ :=
    divStages (E := E.halt Hh) HD (F := fun x => x.2 = true ∧ Hh x.1)
      (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩)
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hB ⟨_, hr₀, ⟨rfl, hHq'⟩, hd₀⟩
  have hq₁' : q₁ = π • q' := hq₁
  subst hq₁'
  obtain ⟨_, hr'', rfl⟩ := (halt_sim Hh).reach
    (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
  have hs' := safeLayer (recursiveRight H.recurs) hmon (H.base.trans hsd) hm
  rw [Tree.go_inr] at hs'
  exact DivAt.rename H.hE H.hsem (hK.known hs'.supports) hπ
    ⟨D'', σ'', hr'', (halt_sim Hh).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd''⟩

end SSA.Pool.PoolTraces.Proofs
