module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Common
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkPastR.Thms
public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Follow

/-!
Adaptations of Krishnaswami’s PoolLawForkPast and PoolLawForkPastR.
Replay each local action of the parent with the child already spawned.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Move

variable {a t : 𝔸} {Q : Fml} {px : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

private theorem FJThr.replay_parent {x : Tree (thrSigF 𝔸 Fml S).R Zd}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zd} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {pp pp' ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) (x.bind k') ca pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) →
      Sound M sem E (Dτ, τ, u.2.2) →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) (k' y) ca pp₁ pp₁' px ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) ∧
        Sound M sem E (Dτ₁, τ₁, u.2.2) := by
  induction h with
  | ret y u =>
    intro τ Dτ pp pp' ps _ hM hD hDτ hfit hsa
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    exact ⟨Dτ, τ, pp, pp', ps, hD, hDτ, rfl, Sys.Reach.refl _, hM, hfit, hsa⟩
  | @step D σ q z k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro τ Dτ pp pp' ps haf hM hD hDτ hfit hsa
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k)
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') ca pp pp' px ps σ τ := hM
    have hD' : D ⊆ Dτ := hD
    have hDτ' : Dτ ⊆ insert a D := hDτ
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_s))
    obtain ⟨z', hFτ⟩ : Fits sem τ (E.part q) := hfit
    obtain ⟨z₀, hF₀, ez, -, -⟩ := hM'.fits_down hFτ
    obtain rfl : z₀ = z := hF₀.prod.func hF.prod
    obtain ⟨eτ, heτ, hpeτ⟩ := Cfg.take_thr hFτ.prod hM'.thr_t
    have hpp : pp'.1 = pp.1 := join_func hM'.hd.1 (join_emp pp.1)
    have h1 : Join pp.1 eτ.1 z₀.1 := by rw [ez, ← hpp]; exact hpeτ.1
    obtain ⟨f, hf, hpf⟩ := join_assoc (join_comm hM'.split.1) hpe.1
    obtain rfl : f = eτ.1 := join_cancel (join_comm hpf) (join_comm h1)
    have hBn : B ⊆ u'.1 := by
      obtain ⟨O, -, -, hBs, -⟩ := hact
      refine (hBs.trans ?_).trans hrest.names
      exact Finset.subset_union_right.trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
    have haB : a ∉ B := fun hb => haf (hBn hb)
    have hdτ : Disjoint B (Dτ ∪ supp z'.1) := by
      rw [← ez]
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      rcases Finset.mem_union.1 hx' with h2 | h2
      · rcases Finset.mem_insert.1 (hDτ' h2) with rfl | h3
        · exact haB hx
        · exact Finset.disjoint_left.1 hd hx (Finset.mem_union_left _ h3)
      · exact Finset.disjoint_left.1 hd hx (Finset.mem_union_right _ h2)
    have hact' : M.ActStep ⟨k₀, v₀⟩ z'.1 B b w' := by rw [← ez]; exact hact
    obtain ⟨h₂, hh₂, _⟩ := ((hsa.runHead hM'.thr_t).base k₀ v₀ (fun b => (κ b).bind k')
      (Tree.bind_node _ _ _) eτ.1 z'.1 hpeτ.1).2 B b w' hact'
      (hdτ.mono_right Finset.subset_union_left)
    obtain ⟨ab, hab, hab'⟩ := join_assoc' hh₂ hf
    obtain rfl : ab = h' := join_cancel hab' hj'
    have htt : τ.pool.val t = some (Tree.node ⟨.inl k₀, v₀⟩ (fun b => (κ b).bind k'), pp') := by
      rw [← Tree.bind_node]
      exact hM'.thr_t
    have step1 := Step.base (M := M) (sem := sem) htt heτ hpeτ hact' hh₂
    have e1 := EStep.mk (D := Dτ) hFτ step1 hdτ
    have hM₂ : FJThr a t Q ((κ b).bind k) ((κ b).bind k') ca (h₂, pp.2) (h₂, pp'.2) px
        (ab, p.2) (σ.setThr t ((κ b).bind k) (ab, p.2))
        (τ.setThr t ((κ b).bind k') (h₂, pp'.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right_t _ _, FMap.val_insert_self _ _ _,
        FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne _).trans hM'.thr_a,
        ⟨join_comm hab, hM'.split.2⟩, ⟨join_emp h₂, hM'.hd.2⟩, hM'.ne⟩
    obtain ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, eq, hreach, hM₁, hfit₁, hsa₁⟩ := ih haf hM₂
      (show D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1 ⊆
          Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [← ez]
        exact names_step_sub hD')
      (show Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 ⊆
          insert a (D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1) by
        rw [← ez, ← Finset.insert_union, ← Finset.insert_union]
        exact names_step_sub hDτ')
      (step1.fits ⟨z', hFτ⟩)
      (hsa.step e1)
    exact ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, eq, (Sys.Reach.step e1).trans hreach, hM₁, hfit₁,
      hsa₁⟩

end Move

section Local

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

private theorem schedule_parent [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hs' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D₀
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
      (hs'.sup.mono (Finset.coe_subset.2 (hD₀.trans hD)))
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

private theorem replay_past_fork [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    {D₁ : Finset 𝔸} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hs : Sound M sem E (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q))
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
  obtain ⟨hPr, pc, pp, hpc, hsplit⟩ := not_thrFault_fork (hs.thread (FMap.val_single_self _ _)).1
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
  obtain ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, -, hreach, hM₁, hfit₁, -⟩ := hM.replay_parent hrun
    haD₂ hDτ hDτ' (step1.fits ⟨z, hFz⟩)
    (hs.step e1)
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

end Local

variable {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}


theorem RunLaw.fork_past [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p := by
  refine RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o hD _ hK hK' hv hv' => ?_
  refine RunLaw.follow_fork hW hE hsem
    (OneLdSound.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hK hv.sound) hK' hv'
    (oneLd_lead_sound fun hD' hD₀ hK₁ hG₁ hstep hKv hVv => ?_)
  have hKu := Known.step hW hK₁ hstep
  have hSu := hG₁.step hstep
  obtain ⟨b, D₂, τ, rfl, hDD, hRF, hcont⟩ :=
    schedule_parent hW hE hI hP hsem hloc htot hs' hD' (hD.trans hD₀) hK₁ hG₁ hstep
  have hsub := (hD₀.trans hD').trans hDD
  constructor
  · refine ShLeB387.of_runsFirst_noAct hRF hsub fun D₃ y p' hrun => ?_
    obtain ⟨Dr', hr, hreach⟩ := hcont D₃ y p' hrun
    exact (ShLeB387.of_reach hreach ((ShLeB387.refl D₁ _).fewer hr)).fewer hD'
  · refine StLe.of_runsFirst hW hE hsem hnb hRF hKu hSu hsub fun D₃ y p' hrun => ?_
    obtain ⟨Dr', hr, hreach⟩ := hcont D₃ y p' hrun
    exact StLe.fewer hW hE hsem (StLe.of_reach hreach (StLe.fewer hW hE hsem (StLe.refl D₁ _) hr
      (Known.reach hW hreach (hKv.mono hD')))) hD' hKv

theorem RunLaw.past_fork [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeR M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p := by
  refine RunLaw.of_valid_pools hW hs' hs fun E _ D₁ q t T o hD _ hK hK' hv hv' => ?_
  obtain ⟨hRF, hcont⟩ := replay_past_fork hW hE hI hP hsem hloc htot hD hv'.sound
    hK' hK hv.sound hv'.sound.here.fits
  constructor
  · refine ShLeB387.poolLe hE hsem (ShLeB387.of_runsFirst_noAct hRF (Finset.Subset.refl D₁)
      fun D₂ y p' hrun => ?_) hK'
    obtain ⟨Dτ₁, τ₁, h3, hreach', hLk⟩ := hcont D₂ y p' hrun
    have hK₂ := Known.reach hW hrun.srun.reach hK
    exact ShLeB387.of_reach hreach' ((ShLeB387.more hW hE hsem hK₂ hrun.names h3).trans
      (fork_late hW hE hsem hK.env hLk))
  · refine StLe.stuck hW hE hsem (StLe.of_runsFirst hW hE hsem hnb hRF hK hv.sound
      (Finset.Subset.refl D₁) fun D₂ y p' hrun => ?_) hK'
    obtain ⟨Dτ₁, τ₁, h3, hreach', hLk⟩ := hcont D₂ y p' hrun
    have hK₂ := Known.reach hW hrun.srun.reach hK
    have hS₂ := hv.sound.reach hrun.srun.reach
    have hKτ := Known.reach hW hreach' hK'
    exact StLe.of_reach hreach' ((StLe.more hW hE hsem hK₂ hrun.names h3).trans
      (fork_late_stuck hW hE hsem hK.env (hS₂.mono h3) hKτ hLk))

end SSA.Pool
