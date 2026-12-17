module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankLocal
public import Silmaril.SSA.Refinement.UniformSwap.RankLaws.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankFirst

/-!
# Fork-past preserves well-founded observer tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
Adapts the forward transition of his `Thread/PoolLawForkPast.lean` to the maximal-successor argument.
-/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool.UniformSwap.Proofs

open Sys.MarkRank Sys.MarkRank.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Late

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X} {G : Finset 𝔸}

theorem lk_rank (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) :
    (sys M sem E).Lead (sys M sem E) (LkRel M sem E G t P Q κ)
      (fun u v => Sys.MarkRank.Below (sys M sem E) u (sys M sem E) v) where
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
        intro test yes
        have r := (pass_rename hE hsem hN (fun c hc => hfix c (hG hc)) _ test).mp yes
        unfold stSmul at r
        rw [eq, eτ, emap] at r
        exact fewer_tests (hD'.trans hDu) test r
  move := (lk_lead hW hE hsem hN).move
  bot := (lk_lead hW hE hsem hN).bot

end Late

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem tests_past_runs (branch : LocalDivergence.FiniteBranching M sem X) [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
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
    (hG : GoodRev M sem D
      ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩ (E.part q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u') :
    ∃ (b : 𝔸) (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), u' = (D₂, τ, q) ∧ D ⊆ D₂ ∧
      LocalTests M sem E t D₂ τ q d (r b) ∧
      ∀ (D₁ : Finset 𝔸) (y : Zd) (p' : Part 𝔸 W Fml),
        TRun M sem E t (r b) d (D₂, τ, q) y (D₁, τ.setThr t (r b y) p', q) →
        ∃ Dr' : Finset 𝔸, Dr' ⊆ D₁ ∧
          (sys M sem E).Reach
            (D, ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q)
            (Dr', τ.setThr t (r b y) p', q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have hG' := hstep.goodRev hG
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
    refine ⟨b, _, _, rfl, hDτ, local_tests branch hW hE hI hP hsem trivial
      (Machine.SafeDTotRev.frame hsafe hjb) hloc (r b) ((hD₀.trans hD).trans hDτ) hK' hG'
      hM.thr_t, fun D₁ y p' hrun => ?_⟩
    obtain ⟨Dr, σr, pp₁, pp₁', ps₁, hrunσ, -, hM₁, hK₁, hb₁, hDr⟩ :=
      hM.trun_par_down hW hI hsem hrun hKR hbD hDτ hbDτ
    obtain ⟨z', hFτ⟩ := ((GoodRev.sound hG').reach hrun.srun.reach).here.fits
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

theorem rank_fork_past (branch : LocalDivergence.FiniteBranching M sem X) [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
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
    MarkEq M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p := by
  refine ⟨hs, hs', ?_, ?_⟩
  · intro U sub test E act T t o q st stop fit yes
    have known := st.known (hs.supports.mono (Finset.coe_subset.mpr sub))
    have good := good_one_of_safeDRev hs sub stop fit
    refine lead_below (oneLd_lead ?_)
      (OneLd.mk (Finset.Subset.refl U) (Finset.Subset.refl U) known good) test yes
    intro D₁ D₂ tbl tk out rest q' u' less base kn gd step k pass
    obtain ⟨b, G, τ, rfl, _, localRun, matchRun⟩ :=
      tests_past_runs branch hW hE hI hP hsem hloc htot hs' less (sub.trans base) kn gd step
    obtain ⟨V, y, r', run, ok⟩ := localRun k pass
    obtain ⟨_, smaller, path⟩ := matchRun V y r' run
    exact fewer_tests less k (pre k path (fewer_tests smaller k ok))
  · intro U sub test E act T t o q st stop fit yes
    have known := st.known (hs'.supports.mono (Finset.coe_subset.mpr sub))
    have other := st.known (hs.supports.mono (Finset.coe_subset.mpr sub))
    have good := good_one_of_safeDRev hs' sub stop fit
    obtain ⟨_, matchRun⟩ := past_fork_runs hW hE hI hP hsem hloc htot hs sub
      other known (GoodRev.sound good) (fits_one_iff.mp fit)
    obtain ⟨_, pc, pp, mem, split, _⟩ := hs.unfold.fork P Q _ rfl
    obtain ⟨_, _, _, _, _, total⟩ := htot pc pp mem split
    obtain ⟨V, y, r', run, pass⟩ := local_tests branch hW hE hI hP hsem trivial
      (Machine.SafeDTotRev.frame total (join_comm split)) hloc _ sub known good (FMap.val_single_self ..) test yes
    obtain ⟨W', _, _, path, pair⟩ := matchRun V y r' run
    have more := known_below hW hE hsem (Known.reach hW run.srun.reach known) W' test pass
    exact pre test path (lead_below (lk_rank hW hE hsem st.env) pair test more)

end Law

end Pool.UniformSwap.Proofs

end SSA
