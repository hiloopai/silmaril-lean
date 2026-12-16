module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Step
import Silmaril.Proofs.SSA.Refinement.Reorder.Show
import Silmaril.Proofs.SSA.Refinement.Reorder.Before
import Silmaril.Proofs.SSA.Refinement.Reorder.Child
import Silmaril.Proofs.SSA.Refinement.Reorder.Joint

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLawForkFirst.lean`.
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
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

private theorem fork_first_switch [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Free M sem E (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p),
      tk, out, rest⟩, q))
    (right : Ready M sem E t (D',
      ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u') :
    Shows M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have fit' := fits_reach (Sys.Reach.step hstep) (by cases hstep with | mk hz _ _ => exact ⟨_, hz⟩)
  have hG' := And.intro fit' (hG.reach (Sys.Reach.step hstep))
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
    refine Shows.of_runsFirst (local_first hW hE hI hP hsem trivial hsafe hloc
      (fun _ => stopN κs) ((hD₀.trans hD).trans hDτ) hK' hG' hM.thr_a) (hGD.trans hDτ)
      fun D₁ y p' hrun => ?_
    obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrunσ, _, hM₁⟩ := trun_down hrun hM (hD.trans hDτ)
    have ready := (right.reach hW hrunσ.srun.reach).more hD₁
    have fit := fits_reach hrun.srun.reach fit'
    have nf := hG'.2.reach hrun.srun.reach
    have ple := forward_order hW hE hsem ready nf fit
      (Forward.run (Finset.Subset.refl D₁) (hrun.names hbD) hM₁ hd ready)
    exact Shows.of_reach hW hrunσ.srun.reach ((Shows.of_pool ple).fewer hW hE hsem hD₁)

theorem fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : Domain M sem (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : Domain M sem (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p := by
  refine ⟨hs, hs', fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known (c := Tree.bind c fun _ => Tree.bind d r)
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  have nf := hs.free E D₁ q t T o hD hSt hSp hF
  have ready := Ready.start hW hsem hs' hD hSt (fits_one_iff.mp hF)
  let pre := Before M sem E t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
    (Tree.bind c fun _ => Tree.bind d r) p D₁
  have lead : (sys M sem E).Lead (sys M sem E) pre
      (fun x y => Ready M sem E t y → Shows M sem E D₁ x y) :=
    before_lead (fun hD' hD₀ hK hG _ st right =>
      fork_first_switch hW hE hI hP hsem hd hloc htot hD' (hD.trans hD₀) (hD₀.trans hD')
        hK hG right st)
  have sim : (sys M sem E).Lead (sys M sem E) (fun x y => pre x y ∧ Ready M sem E t y)
      (Shows M sem E D₁) := {
    step := fun x y z h st => lead.step x y z h.1 st h.2
    move := fun x y b z h mv => by
      obtain ⟨b', w, m, mark, rel⟩ := lead.move x y b z h.1 mv
      exact ⟨b', w, m, mark, rel, h.2.reach hW (Sys.Reach.move m)⟩
    bot := fun x y h hb => lead.bot x y h.1 hb }
  refine Shows.pool hW hE hsem (Shows.of_lead hW sim (fun _ _ h => h.1.same) ?_
    ⟨Before.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hKL nf ready.free, ready⟩) hKR
  intro x y run rel
  cases rel.1 with
  | mk _ _ _ _ _ => exact no_dead_fork nf hF run (FMap.val_single_self _ _)

theorem first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : Domain M sem (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : Domain M sem (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    NoFault.LeS M sem (fun _ => ∅) D (Tree.bind c fun _ => Tree.bind d r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p := by
  refine ⟨hs', hs, fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩
  have hKL := hSt.known (c := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKR := hSt.known (c := Tree.bind c fun _ => Tree.bind d r)
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  obtain ⟨z, hFz⟩ := (fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))).1 hF
  have nf := hs.free E D₁ q t T o hD hSt hSp ⟨z, hFz⟩
  have nf' := hs'.free E D₁ q t T o hD hSt hSp hF
  have localNF := free_iff_no_lFault.mp nf _ (.refl _)
  obtain ⟨hPr, pc, pp, hpc, hsplit⟩ := not_thrFault_fork
    (fun bad => localNF ⟨t, _, _, FMap.val_single_self _ _, bad⟩)
  obtain ⟨lvl, Qc, Sc, m, O, hsafe⟩ := htot pc pp hpc hsplit
  have hz1 : supp z.1 ⊆ D₁ := hKL.whole_sub hsem hFz
  refine Shows.pool hW hE hsem (Shows.of_runsFirst (local_first hW hE hI hP hsem trivial
    (Machine.SafeDTotRev.frame hsafe hsplit) hloc (fun _ => Tree.bind d r) hD hKR
    ⟨hF, nf'⟩ (FMap.val_single_self _ _)) (Finset.Subset.refl D₁) fun D₂ y p' hrun => ?_) hKL
  have hK₂ := Known.reach hW hrun.srun.reach hKR
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (D₂ ∪ supp z.1 ∪ T.th.dom ∪ z.2.1.dom ∪ z.2.2.2.dom ∪ {t})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at ha
  obtain ⟨⟨⟨⟨⟨haD₂, haz1⟩, haT⟩, hah⟩, har⟩, hat⟩ := ha
  have hD₁₂ : D₁ ⊆ D₂ := hrun.names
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
  have nfa := nf.reach (Sys.Reach.step e1)
  obtain ⟨Dτ₁, τ₁, px₁, ps₁, h3, h4, -, hreach, hM₁, hfit₁, hsa₁⟩ := trun_up hrun haD₂ hM
    hDτ hDτ' (step1.fits ⟨z, hFz⟩)
    nfa
  have hreach' : (sys M sem E).Reach
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q) (Dτ₁, τ₁, q) :=
    (Sys.Reach.step e1).trans hreach
  have haτ₁ : a ∈ Dτ₁ := names_of_reach hreach haDτ
  have ready := (Ready.start hW hsem hs hD hSt ⟨_, hFz⟩).reach hW hreach'
  have serial := ((Ready.start hW hsem hs' hD hSt hF).reach hW hrun.srun.reach).more h3
  obtain ⟨_, token, mem⟩ := not_thrFault_stop
    (fun bad => free_iff_no_lFault.mp hsa₁ _ (.refl _) ⟨a, _, _, hM₁.thr_a, bad⟩)
  have eq := Option.some.inj (token.symm.trans hM₁.fj.tok_a)
  have ple := backward_order hW hE hsem serial ready
    (Backward.run (Finset.Subset.refl Dτ₁) haτ₁ hM₁ hd ready (eq ▸ mem) serial.known hfit₁)
  exact Shows.of_reach hW hreach'
    ((Shows.more hW hE hsem hK₂ hD₁₂ h3).trans (Shows.of_pool ple) serial.known)

end Law

end SSA.Refinement.Reorder.Proofs
