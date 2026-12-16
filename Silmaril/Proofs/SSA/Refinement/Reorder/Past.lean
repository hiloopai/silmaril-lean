module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Step
import Silmaril.Proofs.SSA.Refinement.Reorder.Show
import Silmaril.Proofs.SSA.Refinement.Reorder.Before
import Silmaril.Proofs.SSA.Refinement.Reorder.Parent
import Silmaril.Proofs.SSA.Refinement.Reorder.Late

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLawForkPast.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

private theorem fork_past_switch [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hs' : Domain M sem (fun _ => ∅) D₀
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Free M sem E (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p),
      tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u') :
    Shows M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have fit' := fits_reach (Sys.Reach.step hstep) (by cases hstep with | mk hz _ _ => exact ⟨_, hz⟩)
  have hG' := And.intro fit' (hG.reach (Sys.Reach.step hstep))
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
    have hKR := hK.one_tree (c' := Tree.bind d fun x =>
      Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (hs'.supports.mono (Finset.coe_subset.2 (hD₀.trans hD)))
    refine Shows.of_runsFirst (local_first hW hE hI hP hsem trivial
      (Machine.SafeDTotRev.frame hsafe hjb) hloc (r b) ((hD₀.trans hD).trans hDτ) hK' hG'
      hM.thr_t) (hGD.trans hDτ) fun D₁ y p' hrun => ?_
    obtain ⟨Dr, σr, pp₁, pp₁', ps₁, hrunσ, -, hM₁, hK₁, hb₁, hDr⟩ :=
      hM.trun_par_down hW hI hsem hrun hKR hbD hDτ hbDτ
    obtain ⟨z', hFτ⟩ := fits_reach hrun.srun.reach hG'.1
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
    refine (Shows.of_reach hW (hrunσ.srun.reach.trans (Sys.Reach.step e2)) ?_).fewer hW hE hsem hD
    have key : ∀ τ' τ'' : Cfg 𝔸 S W Fml X, τ'' = τ' →
        Shows M sem E G (D₁, τ'', q) (Dr ∪ {b} ∪ supp z₁.1, τ', q) := fun τ' τ'' e =>
      e ▸ (Shows.refl G _).fewer hW hE hsem hsub
    exact key _ _ hM₁.eq

theorem fork_past [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : Domain M sem (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : Domain M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p := by
  refine ⟨hs, hs', fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known
    (c := Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  have nf := hs.free E D₁ q t T o hD hSt hSp hF
  have nf' := hs'.free E D₁ q t T o hD hSt hSp (fits_one_iff.mp hF)
  refine Shows.pool hW hE hsem (Shows.of_lead hW
    (before_lead (D₀ := D₁) (Sw := Shows M sem E D₁) fun hD' hD₀ hK hG right st =>
      fork_past_switch hW hE hI hP hsem hloc htot hs' hD' (hD.trans hD₀) (hD₀.trans hD')
        hK hG st)
    (fun _ _ h => h.same) ?_
    (Before.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hKL nf nf')) hKR
  intro x y run rel
  cases rel with
  | mk _ _ _ _ _ => exact no_dead_fork nf hF run (FMap.val_single_self _ _)

theorem past_fork [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : Domain M sem (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : Domain M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    NoFault.LeS M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p := by
  refine ⟨hs', hs, fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known
    (c := Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  obtain ⟨z, hFz⟩ := (fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))).1 hF
  have nf := hs.free E D₁ q t T o hD hSt hSp ⟨z, hFz⟩
  have nf' := hs'.free E D₁ q t T o hD hSt hSp hF
  have localNF := free_iff_no_lFault.mp nf _ (.refl _)
  obtain ⟨hPr, pc, pp, hpc, hsplit⟩ := not_thrFault_fork
    (fun bad => localNF ⟨t, _, _, FMap.val_single_self _ _, bad⟩)
  obtain ⟨lvl, Qd, Sd, m, O, hsafe⟩ := htot pc pp hpc hsplit
  have hz1 : supp z.1 ⊆ D₁ := hKL.whole_sub hsem hFz
  refine Shows.pool hW hE hsem (Shows.of_runsFirst (local_first hW hE hI hP hsem trivial
    (Machine.SafeDTotRev.frame hsafe (join_comm hsplit)) hloc
    (fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) hD hKR
    ⟨hF, nf'⟩ (FMap.val_single_self _ _)) (Finset.Subset.refl D₁)
    fun D₂ y p' hrun => ?_) hKL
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
  have nfa := nf.reach (Sys.Reach.step e1)
  obtain ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, -, hreach, hM₁, hfit₁, -⟩ := trun_par_up hrun haD₂ hM
    hDτ hDτ' (step1.fits ⟨z, hFz⟩)
    nfa
  have hreach' : (sys M sem E).Reach
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q) (Dτ₁, τ₁, q) :=
    (Sys.Reach.step e1).trans hreach
  have haτ₁ : a ∈ Dτ₁ := names_of_reach hreach haDτ
  have hone : ∀ s ∈ ((Cfg.one T t (Tree.bind d fun x =>
      Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o : Cfg 𝔸 S W Fml X).setThr t
        (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r y)) p').pool.dom, s = t := fun s hs => by
    rcases Finset.mem_insert.1 hs with h | h
    · exact h
    · exact Finset.mem_singleton.1 h
  have fitSerial := fits_reach hrun.srun.reach hF
  exact Shows.of_reach hW hreach' ((Shows.more hW hE hsem hK₂ hD₁₂ h3).trans
    (fork_late hW hE hsem hSt.env ((nf'.reach hrun.srun.reach).more h3)
      fitSerial (LkRel.mk (Finset.Subset.refl Dτ₁) haτ₁ hD₁₂ h3 haD₂ hK₂
      hone hpc hM₁ hfit₁)) (hK₂.mono h3))

end Law

end SSA.Refinement.Reorder.Proofs
