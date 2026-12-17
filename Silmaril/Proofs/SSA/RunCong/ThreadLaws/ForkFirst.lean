module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Common
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkFirstR.Thms
public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.AfterChild
public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.BeforeJoin

/-!
Adaptations of Krishnaswami’s PoolChildRun, PoolLawForkFirst and PoolLawForkFirstR.
Follow the local child, then use the invariant of the actual residual pools.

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

section Replay

variable {a t : 𝔸} {Q : Fml} {pp pp' : Part 𝔸 W Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

variable {Zc : Type u} {k k' : Zc → Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem FJThr.replay_sequential {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E a k' x u y u') :
    ∀ {σ : Cfg 𝔸 S W Fml X} {D' : Finset 𝔸} {px ps : Part 𝔸 W Fml},
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps σ u.2.1 → D' ⊆ u.1 →
      ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), D₁' ⊆ u'.1 ∧
        TRun M sem E t k x (D', σ, u.2.2) y (D₁', σ₁, u.2.2) ∧ u'.2.2 = u.2.2 ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ σ₁ u'.2.1 := by
  induction h with
  | ret y u =>
    intro σ D' px ps hM hD
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    exact ⟨D', σ, px, ps, hD, TRun.ret y _, rfl, hM⟩
  | @step D τ q z' k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro σ D' px ps hM hD
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k) ct
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') pp pp' px ps σ τ := hM
    have hD' : D' ⊆ D := hD
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_a))
    obtain ⟨z, hFσ, ez, -, -⟩ := hM'.fits_down hF
    obtain ⟨eσ, heσ, hpeσ⟩ := Cfg.take_thr hFσ.prod hM'.thr_s
    have h1 : Join p.1 e.1 z.1 := by rw [ez]; exact hpe.1
    obtain ⟨f, hf, hpf⟩ := join_assoc hM'.split.1 hpeσ.1
    obtain rfl : f = e.1 := join_cancel (join_comm hpf) (join_comm h1)
    obtain ⟨ht', hht', hj₂⟩ := join_assoc' hj' hf
    have hact' : M.ActStep ⟨k₀, v₀⟩ z.1 B b w' := by rw [ez]; exact hact
    have hdσ : Disjoint B (D' ∪ supp z.1) := by
      rw [ez]
      exact hd.mono_right (Finset.union_subset_union_left hD')
    have hM₂ : FJThr a t Q ((κ b).bind k) ct ((κ b).bind k') pp pp' (h', p.2) (ht', ps.2)
        (σ.setThr t ((κ b).bind k) (ht', ps.2)) (τ.setThr a ((κ b).bind k') (h', p.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right _ _, FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne.symm _).trans hM'.thr_t, FMap.val_insert_self _ _ _,
        ⟨hht', hM'.split.2⟩, hM'.hd, hM'.ne⟩
    obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrun, eq, hM₁⟩ := ih hM₂
      (show D' ∪ (supp z.1 ∪ supp (b, w')) ∪ supp z.1 ⊆
          D ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [ez]
        exact names_step_sub hD')
    exact ⟨D₁', σ₁, px₁, ps₁, hD₁, TRun.step hFσ hM'.thr_s heσ hpeσ hact' hj₂ hdσ hrun, eq, hM₁⟩

private theorem FJThr.replay_child {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {px ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) →
      Sound M sem E (Dτ, τ, u.2.2) →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) ∧
        Sound M sem E (Dτ₁, τ₁, u.2.2) := by
  induction h with
  | ret y u =>
    intro τ Dτ px ps _ hM hD hDτ hfit hsa
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    exact ⟨Dτ, τ, px, ps, hD, hDτ, rfl, Sys.Reach.refl _, hM, hfit, hsa⟩
  | @step D σ q z k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro τ Dτ px ps haf hM hD hDτ hfit hsa
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k) ct
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') pp pp' px ps σ τ := hM
    have hD' : D ⊆ Dτ := hD
    have hDτ' : Dτ ⊆ insert a D := hDτ
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_s))
    obtain ⟨z', hFτ⟩ : Fits sem τ (E.part q) := hfit
    obtain ⟨z₀, hF₀, ez, -, -⟩ := hM'.fits_down hFτ
    obtain rfl : z₀ = z := hF₀.prod.func hF.prod
    obtain ⟨eτ, heτ, hpeτ⟩ := Cfg.take_thr hFτ.prod hM'.thr_a
    have h1 : Join px.1 eτ.1 z₀.1 := by rw [ez]; exact hpeτ.1
    obtain ⟨f, hf, hpf⟩ := join_assoc hM'.split.1 hpe.1
    obtain rfl : f = eτ.1 := join_cancel (join_comm hpf) (join_comm h1)
    -- the step does not make the id of the child
    have hBn : B ⊆ u'.1 := by
      obtain ⟨O, -, -, hBs, -⟩ := hact
      refine (hBs.trans ?_).trans (hrest.names)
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
    obtain ⟨h₂, hh₂, _⟩ := ((hsa.runHead hM'.thr_a).base k₀ v₀ (fun b => (κ b).bind k')
      (Tree.bind_node _ _ _) eτ.1 z'.1 hpeτ.1).2 B b w' hact'
      (hdτ.mono_right Finset.subset_union_left)
    obtain ⟨ab, hab, hab'⟩ := join_assoc' hh₂ hf
    obtain rfl : ab = h' := join_cancel hab' hj'
    have hta : τ.pool.val a = some (Tree.node ⟨.inl k₀, v₀⟩ (fun b => (κ b).bind k'), px) := by
      rw [← Tree.bind_node]
      exact hM'.thr_a
    have step1 := Step.base (M := M) (sem := sem) hta heτ hpeτ hact' hh₂
    have e1 := EStep.mk (D := Dτ) hFτ step1 hdτ
    have hM₂ : FJThr a t Q ((κ b).bind k) ct ((κ b).bind k') pp pp' (h₂, px.2) (ab, p.2)
        (σ.setThr t ((κ b).bind k) (ab, p.2)) (τ.setThr a ((κ b).bind k') (h₂, px.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right _ _, FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne.symm _).trans hM'.thr_t, FMap.val_insert_self _ _ _,
        ⟨hab, hM'.split.2⟩, hM'.hd, hM'.ne⟩
    obtain ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, eq, hreach, hM₁, hfit₁, hsa₁⟩ := ih haf hM₂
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
    exact ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, eq, (Sys.Reach.step e1).trans hreach, hM₁, hfit₁, hsa₁⟩

end Replay

section Local

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

private theorem schedule_child [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D')
    (hv : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q))
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u') :
    ∃ (b : 𝔸) (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), u' = (D₂, τ, q) ∧ D ⊆ D₂ ∧
      RunsFirstNoAct M sem E b D₂ τ q c (fun _ => stopN κs) ∧
      ∀ (D₁ : Finset 𝔸) (y : Zc) (p' : Part 𝔸 W Fml),
        TRun M sem E b (fun _ => stopN κs) c (D₂, τ, q) y (D₁, τ.setThr b (stopN κs) p', q) →
        ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X), D₁' ⊆ D₁ ∧
          (sys M sem E).Reach
            (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q)
            (D₁', σ₁, q) ∧
          FSRun M sem E t Q κs r 2 (D₁, τ.setThr b (stopN κs) p', q) (D₁, σ₁, q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have hG' := hG.step hstep
  cases hstep with
  | @mk _ _ σ₁ _ s B N z hF hs hdis =>
    obtain rfl : s = t := one_thr_eq hs.mem_pool
    obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, -, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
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
    have hM : FJThr b s Q (Tree.bind c fun _ => Tree.bind d r)
        (Tree.bind d fun x => joinN b (r x)) (Tree.bind c fun _ => stopN κs) pp pp' pc p
        (⟨T, FMap.single s (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) _ :=
      FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) hbt hbT htk
        (FMap.not_mem_dom_iff.1 hbo) hjc hjb
    obtain ⟨lvl, Qc, Sc, m, O, hsafe⟩ := htot pc pp hpc hjc
    have hDτ : D ⊆ D ∪ {b} ∪ supp z₀.1 :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hbD : b ∈ D ∪ {b} ∪ supp z₀.1 :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b))
    refine ⟨b, _, _, rfl, hDτ, local_first_sound_noAct hW hE hI hP hsem trivial hsafe hloc
      (fun _ => stopN κs) ((hD₀.trans hD).trans hDτ) hK' hG' hM.thr_a, fun D₁ y p' hrun => ?_⟩
    obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrunσ, -, hM₁⟩ := hM.replay_sequential hrun (hD.trans hDτ)
    exact ⟨D₁', σ₁, hD₁, hrunσ.srun.reach, FSRun.run (Finset.Subset.refl D₁) (hrun.names hbD)
      hM₁ hd (RunLaw.valid_more (hv.reach hrunσ.srun.reach) hD₁)⟩

private theorem replay_first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    {D₁ : Finset 𝔸} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hs : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q))
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q)
    (hSR : Sound M sem E (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q))
    (hF : Fits sem (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o :
      Cfg 𝔸 S W Fml X) (E.part q)) :
    RunsFirstNoAct M sem E t D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q c
        (fun _ => Tree.bind d r) ∧
      ∀ (D₂ : Finset 𝔸) (y : Zc) (p' : Part 𝔸 W Fml),
        TRun M sem E t (fun _ => Tree.bind d r) c
          (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q) y
          (D₂, (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o).setThr t (Tree.bind d r) p', q) →
        ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X), D₂ ⊆ Dτ₁ ∧
          (sys M sem E).Reach
            (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q) (Dτ₁, τ₁, q) ∧
          BFRun M sem E t Q κs r 0
            (Dτ₁, (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o).setThr t (Tree.bind d r) p', q)
            (Dτ₁, τ₁, q) := by
  obtain ⟨z, hFz⟩ := hF
  obtain ⟨hPr, pc, pp, hpc, hsplit⟩ := not_thrFault_fork (hs.sound.thread (FMap.val_single_self _ _)).1
  obtain ⟨lvl, Qc, Sc, m, O, hsafe⟩ := htot pc pp hpc hsplit
  have hz1 : supp z.1 ⊆ D₁ := hKL.whole_sub hsem hFz
  refine ⟨local_first_sound_noAct hW hE hI hP hsem trivial
    (Machine.SafeDTotRev.frame hsafe hsplit) hloc (fun _ => Tree.bind d r) hD hKR hSR
    (FMap.val_single_self _ _), fun D₂ y p' hrun => ?_⟩
  have hK₂ := Known.reach hW hrun.srun.reach hKR
  have hD₁₂ : D₁ ⊆ D₂ := hrun.names
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₂ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD₂, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have haD : a ∉ D₁ := fun h => haD₂ (hD₁₂ h)
  have hTa : T.th.val a = none := FMap.not_mem_dom_iff.1 haT
  have ht₀ : (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o :
      Cfg 𝔸 S W Fml X).pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p) :=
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
  have hM : FJThr a t Q (Tree.bind c fun _ => Tree.bind d r)
      (Tree.bind d fun x => joinN a (r x)) (Tree.bind c fun _ => stopN κs) pp pp' pc p
      (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) _ :=
    FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) hat hTa
      (tokOne_val_of_ne hat o) rfl hsplit hpp'
  obtain ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, -, hreach, hM₁, hfit₁, hsa₁⟩ := hM.replay_child hrun haD₂
    hDτ hDτ' (step1.fits ⟨z, hFz⟩)
    (hs.sound.step e1)
  have hreach' : (sys M sem E).Reach
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q) (Dτ₁, τ₁, q) :=
    (Sys.Reach.step e1).trans hreach
  have haτ₁ : a ∈ Dτ₁ := names_of_reach hreach haDτ
  exact ⟨Dτ₁, τ₁, h3, hreach', BFRun.run (Finset.Subset.refl Dτ₁) haτ₁ hM₁ hd
    (hs.reach hreach') (RunLaw.child_stop hsa₁ hM₁.thr_a hM₁.fj.tok_a) (hK₂.mono h3) hfit₁⟩

end Local

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem RunLaw.fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p := by
  refine RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o hD _ hK hK' hv hv' => ?_
  refine RunLaw.follow_fork hW hE hsem
    (OneLdSound.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hK hv.sound) hK' hv'
    (oneLd_lead_sound fun hD' hD₀ hK₁ hG₁ hstep hKv hVv => ?_)
  have hKu := Known.step hW hK₁ hstep
  have hSu := hG₁.step hstep
  obtain ⟨b, D₂, τ, rfl, hDD, hRF, hcont⟩ :=
    schedule_child hW hE hI hP hsem hd hloc htot hD' (hD.trans hD₀) hVv hK₁ hG₁ hstep
  have hsub := (hD₀.trans hD').trans hDD
  constructor
  · refine ShLeB387.of_runsFirst_noAct hRF hsub fun D₃ y p' hrun => ?_
    obtain ⟨D₃', σ₁, hD₃, hreach, hFS⟩ := hcont D₃ y p' hrun
    exact ((ShLeB387.of_poolLe (PoolLe.of_isim (fs_run_isim hK₁.env.fresh) (fun _ _ _ h => h.same)
      hFS)).fewer hD₃).of_reach hreach
  · refine StLe.of_runsFirst hW hE hsem hnb hRF hKu hSu hsub fun D₃ y p' hrun => ?_
    obtain ⟨D₃', σ₁, hD₃, hreach, hFS⟩ := hcont D₃ y p' hrun
    have hKσ := Known.reach hW hreach hKv
    have hKl := Known.reach hW hrun.srun.reach hKu
    exact StLe.of_reach hreach (StLe.fewer hW hE hsem (StLe.of_stuck
      (stuck_of_isim hW (fs_run_isim hK₁.env.fresh) (fun _ _ _ h => h.same.1)
        (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd) hFS hKl
        (hKσ.mono hD₃) (hSu.reach hrun.srun.reach) ((hVv.sound.reach hreach).mono hD₃))) hD₃ hKσ)

theorem RunLaw.first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeR M sem (fun _ => ∅) D (Tree.bind c fun _ => Tree.bind d r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p := by
  refine RunLaw.of_valid_pools hW hs' hs fun E _ D₁ q t T o hD _ hK hK' hv hv' => ?_
  obtain ⟨hRF, hcont⟩ := replay_first_fork hW hE hI hP hsem hd hloc htot hD hv'
    hK' hK hv.sound hv'.sound.here.fits
  constructor
  · refine ShLeB387.poolLe hE hsem (ShLeB387.of_runsFirst_noAct hRF (Finset.Subset.refl D₁)
      fun D₂ y p' hrun => ?_) hK'
    obtain ⟨Dτ₁, τ₁, h3, hreach', hBF⟩ := hcont D₂ y p' hrun
    have hK₂ := Known.reach hW hrun.srun.reach hK
    exact ShLeB387.of_reach hreach' ((ShLeB387.more hW hE hsem hK₂ hrun.names h3).trans
      (ShLeB387.of_poolLe (PoolLe.of_isim (bf_run_isim hW) (fun _ _ _ h => h.same) hBF)))
  · refine StLe.stuck hW hE hsem (StLe.of_runsFirst hW hE hsem hnb hRF hK hv.sound
      (Finset.Subset.refl D₁) fun D₂ y p' hrun => ?_) hK'
    obtain ⟨Dτ₁, τ₁, h3, hreach', hBF⟩ := hcont D₂ y p' hrun
    have hK₂ := Known.reach hW hrun.srun.reach hK
    have hS₂ := hv.sound.reach hrun.srun.reach
    have hKτ := Known.reach hW hreach' hK'
    exact StLe.of_reach hreach' ((StLe.more hW hE hsem hK₂ hrun.names h3).trans
      (StLe.of_stuck (stuck_of_isim hW (bf_run_isim hW) (fun _ _ _ h => h.same.1)
        (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd) hBF
        (hK₂.mono h3) hKτ (hS₂.mono h3) (hv'.sound.reach hreach'))))

end SSA.Pool
