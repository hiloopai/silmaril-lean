module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackThrBase.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem bdPerm_seen_mem {Q : Type u} {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} {D : Finset 𝔸}
    (hP : Proph pre x) (hw : x.wait ⊆ D) {m : 𝔸} (hm : m ∈ D) :
    bdPerm pre m ∈ D ∨ bdPerm pre m ∈ (pre.map Prod.snd).toFinset := by
  rcases bdPerm_mem pre m with h | h | h
  · rw [h]
    exact Or.inl hm
  · simp only [List.mem_toFinset, List.mem_map] at h
    obtain ⟨c, hc, hc'⟩ := h
    rw [← hc']
    exact Or.inl (hw (hP.wait c hc))
  · exact Or.inr h

theorem proof_back_thr_out_base (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hbs : BStep M sem y.pool s B N l₀ σ₂') (hmade : l₀.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀ = .node (.release ℓ r) → y.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀ = .node (.stop a p) → stripTok y.priv p = p)
    (hprod : BigJoin (σ₂'.part ((SSA.SC.Pool.Env.liberal M sem E F).part y.env)) σ₂'.slots g₁')
    (hhid : Disjoint l.names y.env.free)
    {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hzD : supp z.1 ⊆ D)
    (hbase : y.pool.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p))
    {acc : Bool} (hacc : acc = true → F y.env.env) :
    BackRestAt M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁
      (⟨σ₂', g₁', y.env, y.wait, y.priv, y.bound, y.seen ∪ B ∪ l.names, y.park⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) := by
  intro D' σ' x' hT hI hDσ hDy hfit hlw hlw' hmv hF₁ hd hout hout₁ hPr hg hg₁ hNs hHeap₁ hI₁
  have hna : ∀ {a' : (thrSigF 𝔸 Fml S).Act} {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, y.pool.pool.val s = some (Tree.node a' κ', p') → a'.kind = Sum.inl k := by
    intro a' κ' p' h
    rw [hbase] at h
    exact (congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)).symm
  cases hbs with
  | @base k' v' κ' p' g₀ w B N b w' h' ht hnf hjw hact hjw' hdv hbN =>
    cases hl
    cases hmv with
    | quiet hg₁g =>
    obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, -, hD', zT, hFT⟩ := hT
    obtain ⟨pre₁, hbs₁, hP₁⟩ := hPr
    obtain rfl : pre = pre₁ := (List.append_cancel_right (hbs₁.symm.trans hbs)).symm
    set ρ := bdPerm pre with hρ
    set U := (pre.map Prod.snd).toFinset with hU
    obtain ⟨-, -, -, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hDy
    have hW := H.w1
    have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
    have hBz : Disjoint B (supp z.1) := hd.mono_right Finset.subset_union_right
    -- the names made are seen after, are no stand-ins, and are not bound to later
    have hBseen : ∀ n ∈ B, n ∈ y.seen ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Z).names := fun n hn =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hn)
    have hBw : ∀ n ∈ B, n ∉ y.wait := fun n hn h => Finset.disjoint_left.1 hBD hn (hDwait h)
    have hρB : ∀ n ∈ B, ρ n = n := fun n hn => hP₁.fix (hBseen n hn) (hBw n hn)
    have hBU : ∀ n ∈ B, n ∉ U := by
      intro n hn h
      simp only [hU, List.mem_toFinset, List.mem_map] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact hP₁.seen c hc (hBseen _ hn)
    have hBmap : B.map ρ.toEmbedding = B := FinPerm.map_eq_of_fixes hρB
    -- the names of the whole of the target
    obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
    have hhe := back_heap_eq hP hPool hTbl hLib hI hout hcc hFT.prod
    have hzT : ∀ n ∈ supp zT.1, n ∈ supp z.1 ∨ n ∈ D ∨ n ∈ U := by
      intro n hn
      rw [hW _ _ _ hhe] at hn
      rcases Finset.mem_union.1 hn with h | h
      · refine Or.inl ?_
        rw [hW _ _ _ hgcc.1]
        exact Finset.mem_union_right _ h
      · have hc := supp_fst_subset_part hI.seenProd (mem_supp_smul.1 h)
        have e1 : n = ρ (ρ⁻¹ n) := by simp
        rw [e1]
        rcases bdPerm_seen_mem hP (hI.seenWait.trans (hI.seenD hDy)) (hI.seenD hDy hc) with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
    have hBzT : Disjoint B (supp zT.1) := by
      refine Finset.disjoint_left.2 fun n hn hn' => ?_
      rcases hzT n hn' with h | h | h
      · exact Finset.disjoint_left.1 hBz hn h
      · exact Finset.disjoint_left.1 hBD hn h
      · exact hBU n hn h
    have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ U := by
      intro n hn
      rw [hbs] at hn
      simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hn
      rcases hn with hn | hn
      · exact Finset.mem_union_right _ hn
      · simp only [List.mem_toFinset, List.mem_map] at hn
        obtain ⟨c, hc, rfl⟩ := hn
        exact Finset.mem_union_left _ (hDbound c hc).2
    have hUbs : U ⊆ (bs.map Prod.snd).toFinset := by
      rw [hbs, List.map_append, List.toFinset_append]
      exact Finset.subset_union_left
    -- the thread in the target, and its frame
    have hT₁ : σ'.pool.val (ρ s) = some (Tree.node ⟨.inl k', ρ • v'⟩
        (fun r => ρ • κ' (ρ⁻¹ • r)), ρ • p') := by
      rw [hPool.pool]
      exact Cfg.pool_smul_node ρ ht
    obtain ⟨e', he', hpe'⟩ := Cfg.take_thr hFT.prod hT₁
    -- the step renamed, and moved to the frame of the target
    have hjwρ := NomSepAlg.join_smul ρ hjw
    have hjw'ρ := NomSepAlg.join_smul ρ hjw'
    have hactρ := hact.smul H.equiv ρ
    rw [hBmap] at hactρ
    have hnfρ : M.step ⟨k', ρ • v'⟩ (ρ • p'.1) ≠ none := by
      have h1 : M.step ⟨k', ρ • v'⟩ (ρ • p'.1) = (M.step ⟨k', v'⟩ p'.1).map fun O => (ρ • ·) '' O :=
        H.equiv ρ ⟨k', v'⟩ p'.1
      intro h2
      rw [h1, Option.map_eq_none_iff] at h2
      exact hnf h2
    obtain ⟨O, hO, hmem, hBsub, hBdw⟩ := hactρ
    have hda : Disjoint B (supp (𝔸 := 𝔸) (⟨k', ρ • v'⟩ : S.Act)) := by
      rw [ActSig.supp_act, ← hBmap]
      show Disjoint (B.map ρ.toEmbedding) (supp (ρ • v'))
      rw [← map_supp]
      exact (Finset.disjoint_map _).2 hdv
    have hBe' : Disjoint B (supp e'.1) :=
      hBzT.mono_right (by rw [hW _ _ _ hpe'.1]; exact Finset.subset_union_right)
    obtain ⟨w₂', O₂, hj₂', hO₂, hmem₂⟩ :=
      (H.loc ⟨k', ρ • v'⟩).move hnfρ hjwρ hO hmem hBsub hda hBdw hjw'ρ hpe'.1 hBe'
    have hactT : M.ActStep ⟨k', ρ • v'⟩ zT.1 B (ρ • b) w₂' := by
      refine ⟨O₂, hO₂, hmem₂, ?_, hBzT⟩
      intro n hn
      have h1 := hBsub hn
      rw [supp_prod, hW _ _ _ hjw'ρ] at h1
      rw [supp_prod, hW _ _ _ hj₂']
      simp only [Finset.mem_union] at h1 ⊢
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exfalso
        refine Finset.disjoint_left.1 hBdw hn ?_
        rw [hW _ _ _ hjwρ]
        exact Finset.mem_union_right _ h1
    have hstT := Step.base (M := M) (sem := sem) hT₁ he' hpe' hactT hj₂'
    have hdT : Disjoint B (D' ∪ supp zT.1) := by
      refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_left.2 fun n hn hn' => ?_, hBzT⟩
      rcases Finset.mem_union.1 (hD' hn') with h | h
      · exact Finset.disjoint_left.1 hBD hn h
      · rcases Finset.mem_union.1 (hbsU h) with h | h
        · exact Finset.disjoint_left.1 hBD hn h
        · exact hBU n hn h
    have hEst : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).step (D', σ', x')
        (D' ∪ (supp zT.1 ∪ supp (ρ • b, w₂')) ∪ supp zT.1,
          σ'.setThr (ρ s) (ρ • κ' (ρ⁻¹ • ρ • b)) (ρ • h', (ρ • p').2), x') :=
      EStep.mk hFT hstT hdT
    -- the names known after, in the source
    set D₁ := D ∪ N ∪ supp z.1 with hD₁
    have hDD₁ : D ⊆ D₁ := Finset.subset_union_left.trans Finset.subset_union_left
    have hNU : ∀ n ∈ N, n ∉ U := by
      intro n hn h
      simp only [hU, List.mem_toFinset, List.mem_map] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact hP₁.seen c hc (hNs hn)
    refine ⟨_, _, x', ?_, Or.inl ⟨hEst, hacc⟩⟩
    refine ⟨pre, hbs₁, hP₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the pool of the target
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [Cfg.smul_setThr, inv_smul_smul]
        show σ'.pool.insert _ _ = (ρ • y.pool).pool.insert _ _
        rw [hPool.pool]
        rfl
      · dsimp only
        rw [Cfg.smul_setThr]
        exact hPool.tok
      · dsimp only
        rw [Cfg.smul_setThr]
        exact hPool.out
      · exact hPool.rest
    · exact ⟨hTbl.lk, hTbl.th⟩
    · -- the liberal environment
      refine ⟨hLib.pool, hLib.tok, hLib.out, hLib.rest, hLib.lk, hLib.th, hLib.prod, hLib.env,
        ⟨hLib.free.1, ?_, ?_⟩, hLib.priv⟩
      · intro n hn
        rcases Finset.mem_union.1 (hLib.free.2.1 hn) with h | h
        · exact Finset.mem_union_left _ h
        · obtain ⟨hnU, hnD⟩ := Finset.mem_sdiff.1 h
          refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hnU, fun h₁ => ?_⟩)
          simp only [hD₁, Finset.mem_union] at h₁
          rcases h₁ with (h₁ | h₁) | h₁
          · exact hnD h₁
          · exact hNU n h₁ hnU
          · exact hnD (hzD h₁)
      · intro n hn
        obtain ⟨hnU, hnD₁⟩ := Finset.mem_sdiff.1 hn
        exact hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hnU, fun h => hnD₁ (hDD₁ h)⟩)
    · -- the heap
      exact fun h zz hj => LzBack.heap_inl H.valSwap H.ownSupp hI₁ hP₁ h zz hj
    · -- the names known in the target
      have hseen₁ : ∀ m ∈ supp b ∪ supp h', ρ m ∈ D₁ ∪ (bs.map Prod.snd).toFinset := by
        intro m hm
        rcases bdPerm_seen_mem hP₁ (fun a ha => hDD₁ (hI.seenD hDy (hI.seenWait ha)))
          (Finset.mem_union_left _ (Finset.mem_union_right _ (hbN hm))) with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (hUbs h)
      have hzT₁ : supp zT.1 ⊆ D₁ ∪ (bs.map Prod.snd).toFinset := by
        intro n hn
        rcases hzT n hn with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
        · exact Finset.mem_union_left _ (hDD₁ h)
        · exact Finset.mem_union_right _ (hUbs h)
      refine Finset.union_subset (Finset.union_subset ?_ (Finset.union_subset hzT₁ ?_)) hzT₁
      · intro n hn
        rcases Finset.mem_union.1 (hD' hn) with h | h
        · exact Finset.mem_union_left _ (hDD₁ h)
        · exact Finset.mem_union_right _ h
      · intro n hn
        rw [supp_prod, hW _ _ _ hj₂'] at hn
        simp only [Finset.mem_union] at hn
        rcases hn with hn | hn | hn
        · have e1 : n = ρ (ρ⁻¹ n) := by simp
          rw [e1]
          exact hseen₁ _ (Finset.mem_union_left _ (mem_supp_smul.1 hn))
        · have e1 : n = ρ (ρ⁻¹ n) := by simp
          rw [e1]
          exact hseen₁ _ (Finset.mem_union_right _ (mem_supp_smul.1 hn))
        · refine hzT₁ ?_
          rw [hW _ _ _ hpe'.1]
          exact Finset.mem_union_right _ hn
    · -- the target fits
      exact Step.fits hstT ⟨zT, hFT⟩
  | fork ht => exact absurd (hna ht) (by simp)
  | stop ht => exact absurd (hna ht) (by simp)
  | stopRest ht => exact absurd (hna ht) (by simp)
  | ret ht =>
    rw [hbase] at ht
    exact absurd (Prod.mk.inj (Option.some.inj ht)).1.symm (Tree.ret_ne_node _ _ _)
  | node ht hno => cases hno <;> exact absurd (hna ht) (by simp)

end

end SSA.V710257e1.SC.Pool
