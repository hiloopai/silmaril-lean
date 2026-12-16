module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkFirst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkFirst.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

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

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_oneLd_lead {α : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X}
    {cR : Tree (thrSigF 𝔸 Fml S).R X} {D₀ : Finset 𝔸}
    {Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (hstep : ∀ {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
      {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}, D' ⊆ D → D₀ ⊆ D' →
      Known E D (⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      GoodRev M sem D (⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)
        (E.part q) →
      (sys M sem E).step (D, ⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩, q) u' →
      Sw u' (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q)) :
    (sys M sem E).Lead (sys M sem E) (OneLd M sem E t (Tree.node α κ) cR p D₀) Sw where
  step u v u' hR hs := by
    cases hR with
    | mk hD hD₀ hK hG => exact hstep hD hD₀ hK hG hs
  move u v acc u' hR hmove := by
    cases hR with
    | @mk D D' T tk out rest q hD hD₀ hK hG =>
      have hK' := Known.move (s := (D, _, q)) hK hmove
      have hG' := EMove.goodRev (s := (D, _, q)) hmove hG
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True) (c' := cR) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨acc, _, hmv, id, OneLd.mk hsub (hD₀.trans (sys_move_mono hmv)) hK' hG'⟩
  bot u v hR hb := by
    cases hR with
    | mk hD hD₀ hK hG => exact one_not_atBot hb

theorem proof_fork_first_switch [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind c fun _ => Tree.bind d r) p)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : GoodRev M sem D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p),
      tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u') :
    ShLeB387 M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have hG' := EStep.goodRev (s := (D, _, q)) hstep hG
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
    refine ShLeB387.of_runsFirst (local_first hW hE hI hP hsem trivial hsafe hloc
      (fun _ => stopN κs) ((hD₀.trans hD).trans hDτ) hK' hG' hM.thr_a) (hGD.trans hDτ)
      fun D₁ y p' hrun => ?_
    obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrunσ, -, hM₁, hsafe₁⟩ := hM.trun_down hrun
      (hD.trans hDτ) (hs'.weaken hD₀ (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    have ple : PoolLe M sem E D₁ _ σ₁ q := PoolLe.of_isim (fs_isim hK.env.fresh)
      (fun _ _ _ h => h.same) (FSRel.run (Finset.Subset.refl D₁) (hrun.names hbD) hM₁ hd
        (hsafe₁.weaken hD₁ (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)))
    exact ((ShLeB387.of_poolLe ple).fewer hD₁).of_reach hrunσ.srun.reach

end Law

end Pool

end SSA
