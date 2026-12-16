module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong5.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong6.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

section Stage

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}
  {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
  {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}

theorem BdryAtRev.proof_thr' (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    u'.2.1.pool.val t = some (Tree.dagger c' a, r) := by
  obtain ⟨D', σ', q'⟩ := u'
  obtain ⟨σ₂, g₁, q''⟩ := x
  obtain ⟨c₀, hc₀, hcc⟩ := hB.right.thr hB.thr
  obtain rfl : c₀ = Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c') := hcc
  have hJ := hB.join
  cases hJ with
  | mk hsp _ _ _ _ =>
    rw [Tree.go_inr] at hc₀
    exact hsp.pool.left hc₀

theorem proof_bdry_div_stageRev (H : LoopHypRev M sem J sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) (ℓ : ℕ) :
    DivF M sem E F u' ∨
      ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A)
        (r₂ : Part 𝔸 W Fml) (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₃ ∧ F s₃.2.2 ∧
          BdryAtRev M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
          DivF M sem E F (D₂, σc₂, qc₂) ∧
          ((∀ m, ℓ ≤ m → ∀ a', Tree.rounds c' m a ≠ Tree.ret (Sum.inr a')) →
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
    (resume_splitRev H.hW).div hR₁ hdiv
  -- from a state in `F` the gate is open
  have hG := gate_of_ok (M := M) (sem := sem) (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (fun u u' ho h => resume_keep hstuck ho h)
  have hA := gate_agree (M := M) (sem := sem) (E := E) (d := Tree.go c) (d' := Tree.go c')
    (fun _ => rfl) F (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
  -- the first pool with `m` rounds of `c'` goes on as the pool of `c'`, or a result on the right is taken
  have key : FutJ M sem E (Tree.go c') F (D, σ₁.setThr t (Tree.rounds c' m a) r, x) ∨
      ∃ (Dw : Finset 𝔸) (σw : Cfg 𝔸 S W Fml (Y ⊕ A))
        (xw : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (bw : Bool),
        (sys M sem (E.loop M sem c F)).Reach
          (D, σ₁.setThr t (Tree.rounds c' m a) r, (x, false)) (Dw, σw, (xw, bw)) ∧
        (sys M sem ((E.resume M sem (Tree.go c') F).gate
          fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).Reach
          (D, σ₁.setThr t (Tree.rounds c' m a) r, (x, false)) (Dw, σw, (xw, bw)) ∧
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
    obtain ⟨hst, Dc, σc₀, qc₀, hDDc, hDc, hK₀, hBc, hnext⟩ := hB.next H hF m hUw ho
    rw [hst] at ho
    have hdc : DivF M sem E F (Dw, σc₀, qc₀) :=
      (hfut.divF H.hW H.hM hBc).more H.hW H.hE H.hsem hF hK₀ (hB.base.trans hDDc) hDc
    have hVE : (W3r M sem E (Tree.go c')).joined.Reach
        (D, σ₁.setThr t (Tree.rounds c' m a) r, x) (Dw, σw, xw) := by
      obtain ⟨_, h, rfl⟩ := (gate_sim (M := M) (sem := sem)
        (E₀ := E.resume M sem (Tree.go c') F)
        (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).reach rfl hVw
      exact reach_resume_iff.1 h
    by_cases hℓ : ∀ m', ℓ ≤ m' → ∀ a'', Tree.rounds c' m' a ≠ Tree.ret (Sum.inr a'')
    · have hNR : NoRight t (D, σ₁.setThr t (Tree.rounds c' m a) r, x) := by
        refine ⟨hB.id, fun a'' p e => ?_, fun a'' p e => ?_⟩
        · rw [show (σ₁.setThr t (Tree.rounds c' m a) r).pool.val t =
            some (Tree.rounds c' m a, r) from FMap.val_insert_self _ _ _] at e
          exact hℓ m hℓm a'' (congrArg Prod.fst (Option.some.inj e))
        · have hs : t ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some e
          rw [hB.right.out_empty] at hs
          exact absurd hs (Finset.notMem_empty _)
      rcases (resume_merge H.hW H.hM).reach_step (NoRight t)
        (fun u u' h hs hμ => by
          rcases hs with ha | hb
          · exact h.estep ha hμ
          · exact h.emove hb)
        (fun u b u' h hm => h.emove hm) hVE (hB.right_brel m) hNR with
        ⟨v₁, v₂, v', h1, h2, h3, hBw⟩ | ⟨v', -, -, hNRw⟩
      · obtain ⟨ρ'₀, hBd⟩ := hnext v' hBw
        exact ⟨v', Dw, _, xw, a', r', σc₀, qc₀, ρ'₀, h1.trans ((Sys.Reach.step h2).trans h3),
          by rw [hBw.q_eq]; exact hFw, hBd, hdc, fun _ => ⟨v₁, v₂, h1, h2, h3⟩⟩
      · exact (hNRw.2.2 a' r' ho).elim
    · obtain ⟨v', hr', hBw⟩ := (resume_merge H.hW H.hM).reach (hB.right_brel m) hVE
      obtain ⟨ρ'₀, hBd⟩ := hnext v' hBw
      exact ⟨v', Dw, _, xw, a', r', σc₀, qc₀, ρ'₀, hr', by rw [hBw.q_eq]; exact hFw, hBd, hdc,
        fun h => absurd h hℓ⟩

theorem proof_divF_daggerRev (H : LoopHypRev M sem J sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) : DivF M sem E F u' := by
  -- the first stage ends in `F`
  rcases proof_bdry_div_stageRev H hF hmk hstuck hB hd 0 with
    h | ⟨s₀, D₀, σ₁₀, x₀, a₀, r₀, σc₀, qc₀, ρ'₀, hr₀, hFs₀, hB₀, hd₀, -⟩
  · exact h
  refine ⟨s₀, hr₀, hFs₀, ?_⟩
  have hstepF : ∀ {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}, (sys M sem E).step s s' →
      F s.2.2 → F s'.2.2 := fun {s s'} hst hFs => by
    rw [sreach_env (Relation.ReflTransGen.single hst)]
    exact hFs
  -- from then on each stage has a step
  refine ⟨fun s => F s.2.2 ∧ ((sys M sem E).Div s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A))
      (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A) (r₂ : Part 𝔸 W Fml)
      (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
      (sys M sem E).SReach s s₃ ∧ BdryAtRev M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
        DivF M sem E F (D₂, σc₂, qc₂)),
    ⟨hFs₀, Or.inr ⟨s₀, _, _, _, _, _, _, _, _, Relation.ReflTransGen.refl, hB₀, hd₀⟩⟩, ?_⟩
  have hdiv : ∀ s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q, F s.2.2 → (sys M sem E).Div s →
      (sys M sem E).bot s ∨ ∃ s', (sys M sem E).step s s' ∧ F s'.2.2 ∧
        ((sys M sem E).Div s' ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A))
      (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A) (r₂ : Part 𝔸 W Fml)
      (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
      (sys M sem E).SReach s' s₃ ∧ BdryAtRev M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
        DivF M sem E F (D₂, σc₂, qc₂)) := fun s hFs hs => by
    rcases hs.unfold with hb | ⟨s', hst, hd'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨s', hst, hstepF hst hFs, Or.inl hd'⟩
  rintro s ⟨hFs, hs | ⟨s₃, D₂, σ₁₂, x₂, a₂, r₂, σc₂, qc₂, ρ'₂, hsr, hB₂, hd₂⟩⟩
  · exact hdiv s hFs hs
  · rcases Relation.ReflTransGen.cases_head hsr with rfl | ⟨s', hst, hsr'⟩
    · -- the thread is about to start a round
      by_cases hbot : Tree.dagger c' a₂ = ⊥
      · left
        have h := hB₂.proof_thr'
        rw [hbot] at h
        exact ⟨t, r₂, h⟩
      · obtain ⟨ℓ, hℓ⟩ := Tree.rounds_ne_ret_inr hbot
        rcases proof_bdry_div_stageRev H hF hmk hstuck hB₂ hd₂ ℓ with
          hdv | ⟨s₃', D₃, σ₁₃, x₃, a₃, r₃, σc₃, qc₃, ρ'₃, -, -, hB₃, hd₃, hprog⟩
        · exact hdiv s hFs (hdv.div hstuck hFs)
        · obtain ⟨v₁, v₂, h1, h2, h3⟩ := hprog hℓ
          obtain ⟨hs1, hFv₁⟩ := sreach_of_stuck hstuck h1 hFs
          have hFv₂ : F v₂.2.2 := hstepF h2 hFv₁
          obtain ⟨hs3, -⟩ := sreach_of_stuck hstuck h3 hFv₂
          rcases Relation.ReflTransGen.cases_head hs1 with rfl | ⟨s', hst, hrest⟩
          · exact Or.inr ⟨v₂, h2, hFv₂, Or.inr ⟨s₃', _, _, _, _, _, _, _, _, hs3, hB₃, hd₃⟩⟩
          · exact Or.inr ⟨s', hst, hstepF hst hFs,
              Or.inr ⟨s₃', _, _, _, _, _, _, _, _, (hrest.tail h2).trans hs3, hB₃, hd₃⟩⟩
    · exact Or.inr ⟨s', hst, hstepF hst hFs,
        Or.inr ⟨s₃, _, _, _, _, _, _, _, _, hsr', hB₂, hd₂⟩⟩

theorem proof_divAt_daggerRev (H : LoopHypRev M sem J sd c c') {p : Part 𝔸 W Fml} {q : E.Q}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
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
  have HD : LoopHypRev M sem J D c c' := H.mono hsd
  have hKh : Start (E.halt Hh) D T t p o (q, b) :=
    ⟨hK.env.halt hH, hK.id, hK.tbl, hK.part, hK.tok,
      fun π hπ => Prod.ext (hK.state π hπ) rfl⟩
  obtain ⟨σ₁, x, ρ', hB⟩ := BdryAtRev.start (E := E.halt Hh) (q := (q, b)) HD
    (Finset.Subset.refl D) ha hm hKh hF
  obtain ⟨⟨D'', σ'', q₁, b₁⟩, hr', ⟨hb₁, π, hπ, hq₁⟩, hd''⟩ :=
    proof_divF_daggerRev (E := E.halt Hh) HD (F := fun x => x.2 = true ∧ Hh x.1)
      (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩)
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hB ⟨_, hr₀, ⟨rfl, hHq'⟩, hd₀⟩
  have hq₁' : q₁ = π • q' := hq₁
  subst hq₁'
  obtain ⟨_, hr'', rfl⟩ := (halt_sim Hh).reach
    (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
  have hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' a) p :=
    Machine.SafeDRev.dagger H.hcs' H.hc' hsd ha hm
  exact DivAt.rename H.hE H.hsem (hK.known hs'.supports) hπ
    ⟨D'', σ'', hr'', (halt_sim Hh).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd''⟩

end Stage

section Congruence

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

theorem LeRev.proof_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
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
      LeRev M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have H : LoopHypRev M sem J sd c c' := ⟨hW, hM, hE, hI, hsem, hJ, hcs, hcs', hc, hc', hle⟩
  have hfin := showsFin_daggerRev hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm
  refine ⟨Machine.SafeDRev.dagger hcs hc hsd ha hm, Machine.SafeDRev.dagger hcs' hc' hsd ha hm,
    ⟨hfin.ends, hfin.covers, ?_, ?_⟩⟩
  · intro E _ D₁ q t T o hD hK _ hF q' hd
    exact proof_divAt_daggerRev H (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD)) (hJ D D₁ hD hm) hK
      hF q' hd
  · intro E _ D₁ q t T o hD hK _ hF hi
    exact infs_daggerRev H (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD)) (hJ D D₁ hD hm) hK
      hF hi

theorem EquivRev.proof_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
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
      EquivRev M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    EquivRev M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  ⟨LeRev.proof_dagger hW hM hE hI hsem hJ hcs hcs' hc hc'
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    LeRev.proof_dagger hW hM hE hI hsem hJ hcs' hcs hc' hc
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Congruence

end Pool

end SSA
