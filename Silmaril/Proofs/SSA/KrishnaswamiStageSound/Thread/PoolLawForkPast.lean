module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkFirst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkPast.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Late

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X} {G : Finset 𝔸}

theorem proof_lk_lead_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G)
    {Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (hsw : ∀ {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {π : FinPerm 𝔸},
      Known E D σ q → G ⊆ D → (∀ a ∈ G, π a = a) → D' ⊆ D.map π.toEmbedding →
      Sw (D, σ, q) (D', π • σ, π • q)) :
    (sys M sem E).Lead (sys M sem E) (LkRel M sem E G t P Q κ) Sw where
  step u v u' hR hstep := by
    cases hR with
    | @mk D D' D₀ σ τ q a pp pp' pc ps hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
      have hK' := Known.step hW (s := (D, σ, q)) (hK.mono hD₀) hstep
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := hone s hs.mem_pool
        obtain ⟨pc₁, pp₁, pp₁', z₀, b, T', rfl, rfl, hPr, -, -, -, -, -, -, -, -⟩ :=
          hs.fork_inv hM.thr_s
        have haD : a ∈ D := hD' haD'
        have hbD : b ∉ D := fun h => Finset.disjoint_left.1 hd (Finset.mem_singleton_self b)
          (Finset.mem_union_left _ h)
        obtain ⟨π, hπ⟩ : ∃ π : FinPerm 𝔸, π = FinPerm.swap a b := ⟨_, rfl⟩
        have hπb : π b = a := by rw [hπ]; exact FinPerm.swap_apply_right a b
        have hfix : ∀ c ∈ D₀, π c = c := fun c hc => by
          rw [hπ]
          exact FinPerm.swap_apply_of_ne_of_ne (fun e => haD₀ (e ▸ hc))
            (fun e => hbD (hD₀ (e ▸ hc)))
        have eq : π • q = q := hK.state π fun c hc => hfix c (Finset.mem_coe.1 hc)
        have eσ : π • σ = σ := hK.pool π fun c hc => hfix c (Finset.mem_coe.1 hc)
        have et : π s = s := hfix s (Cfg.supports_thr hK.pool hM.thr_s).1
        have eg : π • E.part q = E.part q := by
          rw [← hN.part π (fun c hc => hfix c (hG hc)) q, eq]
        have hs' : Step M sem σ (E.part q) s {a} {a} (π • σ₁) := by
          have h1 := hs.smul hE hsem π
          rw [eσ, eg, et, Finset.map_singleton] at h1
          exact hπb ▸ h1
        obtain ⟨pc₂, pp₂, pp₂', z₂, a₂, T₂, eB, -, -, hpc₂, hjc₂, -, -, hact₂, -, -, eσ'⟩ :=
          hs'.fork_inv hM.thr_s
        obtain rfl : a = a₂ := Finset.singleton_injective eB
        obtain ⟨-, hjb₂, rfl⟩ := hact₂.fork_inv
        obtain rfl : pc₂ = pc := hPr ps pc₂ pc hpc₂ hpc ⟨pp₂, join_comm hjc₂⟩
          ⟨pp, join_comm hM.split⟩
        obtain rfl : pp₂ = pp := join_cancel (join_comm hjc₂) (join_comm hM.split)
        obtain rfl : pp₂' = pp' := join_func hjb₂ hM.hd
        have eτ : π • σ₁ = τ := eσ'.trans hM.eq.symm
        have hDu : D ⊆ D ∪ {b} ∪ supp z.1 :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have emap : (D ∪ {b} ∪ supp z.1).map π.toEmbedding = D ∪ {b} ∪ supp z.1 := by
          rw [hπ]
          exact FinPerm.map_swap_of_mem (hDu haD) (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self b)))
        have h := hsw (D' := D') hK' ((hG.trans hD₀).trans hDu) (π := π)
          (fun c hc => hfix c (hG hc)) (by rw [emap]; exact hD'.trans hDu)
        rw [eq, eτ] at h
        exact h
  move u v acc u' hR hmove := by
    cases hR with
    | @mk D D' D₀ σ τ q a pp pp' pc ps hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
      cases hmove with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have haD : a ∈ D := hD' haD'
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hmade : a ∉ l.made := fun h' => haB (hN.fresh _ _ _ _ _ _ hmE h')
        obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hFτ hmv hmade
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hF hF₂.prod haz hmade)
        obtain ⟨hq', hl⟩ := hK.env.made D₀ q B N l acc q' (Finset.Subset.refl _) hK.state hmE
        have hsub : D₀ ∪ B ∪ l.given ⊆ D₀ ∪ B :=
          Finset.union_subset (Finset.Subset.refl _)
            ((hmv.given_subset hK.pool).trans Finset.subset_union_left)
        have hK₁ : Known E (D₀ ∪ B) σ₁ q' :=
          ⟨hK.env.mono Finset.subset_union_left,
            hmv.supports (hK.pool.mono (Finset.coe_subset.2 Finset.subset_union_left))
              ((MvLbl.supports_iff.1 hl).trans hsub),
            hq'.mono (Finset.coe_subset.2 hsub)⟩
        have hpool : σ₁.pool = σ.pool := by cases hmv <;> rfl
        have hBN : B ⊆ N := hK.env.known _ _ _ _ _ _ hmE
        refine ⟨acc, _, EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD')), id,
          LkRel.mk (D₀ := D₀ ∪ B) ?_
            (Finset.mem_union_left _ (Finset.mem_union_left _ haD'))
            (hG.trans Finset.subset_union_left)
            (Finset.union_subset (hD₀.trans (Finset.subset_union_left.trans
              Finset.subset_union_left)) (hBN.trans (Finset.subset_union_right.trans
              Finset.subset_union_left)))
            (fun h => (Finset.mem_union.1 h).elim haD₀ haB) hK₁
            (fun s hs => hone s (hpool ▸ hs)) hpc hM' ⟨z₂', hF₂'⟩⟩
        rw [← ez]
        exact names_step_sub hD'
  bot u v hR hb := by
    cases hR with
    | @mk D D' D₀ σ τ q a pp pp' pc ps hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
      obtain ⟨s, p₁, hs⟩ := hb
      obtain rfl := hone s (FMap.mem_dom_of_eq_some hs)
      exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hM.thr_s.symm.trans hs))).1.symm

end Late

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_fork_past_runs [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D')
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u') :
    ∃ (b : 𝔸) (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), u' = (D₂, τ, q) ∧ D ⊆ D₂ ∧
      RunsFirstNoAct M sem E t D₂ τ q d (r b) ∧
      ∀ (D₁ : Finset 𝔸) (y : Zd) (p' : Part 𝔸 W Fml),
        TRun M sem E t (r b) d (D₂, τ, q) y (D₁, τ.setThr t (r b y) p', q) →
        ∃ Dr' : Finset 𝔸, Dr' ⊆ D₁ ∧
          (sys M sem E).Reach
            (D, ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q)
            (Dr', τ.setThr t (r b y) p', q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have hG' := hG.step hstep
  cases hstep with
  | @mk _ _ σ₁ _ s B N z hF hs hdis =>
    obtain rfl : s = t := one_thr_eq hs.mem_pool
    obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, hPr, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
      hs.fork_inv (FMap.val_single_self _ _)
    obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
    obtain rfl := hz₀.func hF.prod
    have hbt : b ≠ s := fun e => hbp (by
      rw [e]
      exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
    have htk : tk.val b = none := by
      cases htk : tk.val b with
      | none => rfl
      | some Q' =>
        obtain ⟨r₁, -, hr₁⟩ := hF.prod.take
          (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk))
        rw [Cfg.part_tok_of htk] at hr₁
        exact (hbz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r₁, join_comm hr₁⟩))).elim
    have hM : FJThr b s Q (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
        (Tree.bind d (r b)) cc pp pp' pc p
        (⟨T, FMap.single s (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) _ :=
      FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) hbt hbT htk
        (FMap.not_mem_dom_iff.1 hbo) hjc hjb
    obtain ⟨lvl, Qd, Sd, m, O, hsafe⟩ := htot pc pp hpc hjc
    have hbD : b ∉ D := fun h => Finset.disjoint_left.1 hdis (Finset.mem_singleton_self b)
      (Finset.mem_union_left _ h)
    have hDτ : D ⊆ D ∪ {b} ∪ supp z₀.1 :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hbDτ : b ∈ D ∪ {b} ∪ supp z₀.1 :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b))
    have hKR := hK.one_tree (c' := Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (hs'.supports.mono (Finset.coe_subset.2 (hD₀.trans hD)))
    refine ⟨b, _, _, rfl, hDτ, local_first_sound_noAct hW hE hI hP hsem trivial
      (Machine.SafeDTotRev.frame hsafe hjb) hloc (r b) ((hD₀.trans hD).trans hDτ) hK' hG'
      hM.thr_t, fun D₁ y p' hrun => ?_⟩
    obtain ⟨Dr, σr, pp₁, pp₁', ps₁, hrunσ, -, hM₁, hK₁, hb₁, hDr⟩ :=
      hM.trun_par_down hW hI hsem hrun hKR hbD hDτ hbDτ
    obtain ⟨z', hFτ⟩ := (hG'.reach hrun.srun.reach).here.fits
    obtain ⟨z₁, hFσ, -, -, hbz₁⟩ := hM₁.fits_down hFτ
    have step2 := Step.fork (M := M) (sem := sem) (g := E.part q) hM₁.thr_s hPr hpc hM₁.split
      (FMap.not_mem_dom_iff.2 hM₁.fj.no_a) (FMap.not_mem_dom_iff.2 hM₁.fj.no_out)
      (TAct.fork b Q hM₁.fj.na hM₁.hd) hFσ.prod hbz₁
    have hz₁ : supp z₁.1 ⊆ Dr := hK₁.whole_sub hsem hFσ
    have e2 := EStep.mk (D := Dr) hFσ step2
      (Finset.disjoint_singleton_left.2 fun h =>
        (Finset.mem_union.1 h).elim hb₁ fun h => hb₁ (hz₁ h))
    have hsub : Dr ∪ {b} ∪ supp z₁.1 ⊆ D₁ :=
      Finset.union_subset (Finset.union_subset hDr
        (Finset.singleton_subset_iff.2 (hrun.names hbDτ))) (hz₁.trans hDr)
    have key : ∀ (v₀ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (N₀ : Finset 𝔸)
        (τ' τ'' : Cfg 𝔸 S W Fml X), τ'' = τ' → (sys M sem E).Reach v₀ (N₀, τ', q) →
        (sys M sem E).Reach v₀ (N₀, τ'', q) := fun _ _ _ _ e h => by
      rw [e]
      exact h
    exact ⟨_, hsub, key _ _ _ _ hM₁.eq (hrunσ.srun.reach.trans (Sys.Reach.step e2))⟩

theorem proof_fork_past_switch_sound [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u') :
    ShLeB387 M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q) := by
  obtain ⟨b, D₂, τ, rfl, hDD, hRF, hcont⟩ :=
    proof_fork_past_runs hW hE hI hP hsem hloc htot hs' hD hD₀ hK hG hstep
  refine ShLeB387.of_runsFirst_noAct hRF (hGD.trans hDD) fun D₁ y p' hrun => ?_
  obtain ⟨Dr', hsub, hreach⟩ := hcont D₁ y p' hrun
  exact (ShLeB387.of_reach hreach ((ShLeB387.refl G _).fewer hsub)).fewer hD

theorem proof_past_fork_runs [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    {D₁ : Finset 𝔸} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) q)
    (hSR : Sound M sem E (D₁, Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o, q))
    (hF : Fits sem (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o :
      Cfg 𝔸 S W Fml X) (E.part q)) :
    RunsFirstNoAct M sem E t D₁ (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) q d
        (fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) ∧
      ∀ (D₂ : Finset 𝔸) (y : Zd) (p' : Part 𝔸 W Fml),
        TRun M sem E t (fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) d
          (D₁, Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o, q) y
          (D₂, (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o).setThr t
            (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r y)) p', q) →
        ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X), D₂ ⊆ Dτ₁ ∧
          (sys M sem E).Reach
            (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q) (Dτ₁, τ₁, q) ∧
          LkRel M sem E D₁ t P Q (fpR cc r y)
            (Dτ₁, (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o).setThr t
              (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r y)) p', q)
            (Dτ₁, τ₁, q) := by
  obtain ⟨z, hFz⟩ := hF
  obtain ⟨hPr, pc, pp, hpc, hsplit, hch⟩ := hs.unfold.fork P Q _ rfl
  obtain ⟨lvl, Qd, Sd, m, O, hsafe⟩ := htot pc pp hpc hsplit
  have hz1 : supp z.1 ⊆ D₁ := hKL.whole_sub hsem hFz
  refine ⟨local_first_sound_noAct hW hE hI hP hsem trivial
    (Machine.SafeDTotRev.frame hsafe (join_comm hsplit)) hloc
    (fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) hD hKR hSR
    (FMap.val_single_self _ _), fun D₂ y p' hrun => ?_⟩
  have hK₂ := Known.reach hW hrun.srun.reach hKR
  have hD₁₂ : D₁ ⊆ D₂ := hrun.names
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₂ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD₂, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have haD : a ∉ D₁ := fun h => haD₂ (hD₁₂ h)
  have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
  have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o :
      Cfg 𝔸 S W Fml X).pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p) :=
    FMap.val_single_self _ _
  obtain ⟨e₀, -, hpe⟩ := hFz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
  rw [Cfg.part_thr_of ht₀] at hpe
  have hpa : a ∉ pp.2.1.dom := FMap.not_mem_dom_iff.2
    (hdl_none_of_sub (Sub.trans ⟨pc, hsplit⟩ (Sub.of_join_left hpe)) (FMap.not_mem_dom_iff.1 hah))
  obtain ⟨pp', hpp'⟩ : ∃ pp', Join pp (hdl W a Q) pp' := ⟨_, join_hdl_of_not_mem Q hpa⟩
  have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) ht₀ hPr hpc hsplit
    (show a ∉ (FMap.single t _).dom from FMap.not_mem_dom_iff.2 (by simp [hat]))
    (show a ∉ (FMap.empty : FMap 𝔸 (X × Part 𝔸 W Fml)).dom by simp)
    (TAct.fork a Q hTa hpp') hFz.prod har
  have e1 := EStep.mk (D := D₁) hFz step1
    (Finset.disjoint_singleton_left.2 fun h => (Finset.mem_union.1 h).elim haD haz1)
  have hDτ : D₁ ⊆ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have haDτ : a ∈ D₁ ∪ {a} ∪ supp z.1 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have hDτ' : D₁ ∪ {a} ∪ supp z.1 ⊆ insert a D₁ := by
    intro b hb
    simp only [Finset.mem_union, Finset.mem_singleton] at hb
    rcases hb with (h1 | h1) | h1
    · exact Finset.mem_insert_of_mem h1
    · exact h1 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hz1 h1)
  have hM : FJThr a t Q (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.bind d (r a)) cc pp pp' pc p
      (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) _ :=
    FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) hat hTa
      (tokOne_val_of_ne hat o) rfl hsplit hpp'
  have hcha := hch a fun h => haD (hD h)
  obtain ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, -, hreach, hM₁, hfit₁, -⟩ := hM.trun_par_up hrun
    haD₂ hDτ hDτ' (step1.fits ⟨z, hFz⟩)
    ((hcha.2 pp' hpp').weaken (Finset.insert_subset haDτ (hD.trans hDτ))
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
  have hreach' : (sys M sem E).Reach
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q) (Dτ₁, τ₁, q) :=
    (Sys.Reach.step e1).trans hreach
  have haτ₁ : a ∈ Dτ₁ := names_of_reach hreach haDτ
  have hone : ∀ s ∈ ((Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o :
      Cfg 𝔸 S W Fml X).setThr t
        (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r y)) p').pool.dom, s = t := fun s hs => by
    rcases Finset.mem_insert.1 hs with h | h
    · exact h
    · exact Finset.mem_singleton.1 h
  exact ⟨Dτ₁, τ₁, h3, hreach', LkRel.mk (Finset.Subset.refl Dτ₁) haτ₁ hD₁₂ h3 haD₂ hK₂
    hone hpc hM₁ hfit₁⟩

theorem LeSRev.proof_past_fork_noAct [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeSRev M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p := by
  refine ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known
    (c := Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  obtain ⟨hRF, hcont⟩ := proof_past_fork_runs hW hE hI hP hsem hloc htot hs hD hKL hKR
    (GoodRev.sound (u := (D₁, Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o, q))
      (good_one_of_safeDRev hs' hD hSp hF))
    ((fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))).1 hF)
  refine ShLeB387.poolLe hE hsem (ShLeB387.of_runsFirst_noAct hRF (Finset.Subset.refl D₁)
    fun D₂ y p' hrun => ?_) hKL
  obtain ⟨Dτ₁, τ₁, h3, hreach', hLk⟩ := hcont D₂ y p' hrun
  have hK₂ := Known.reach hW hrun.srun.reach hKR
  exact ShLeB387.of_reach hreach' ((ShLeB387.more hW hE hsem hK₂ hrun.names h3).trans
    (fork_late hW hE hsem hSt.env hLk))

end Law

end Pool

end SSA
