module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkPastR.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkPast.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkPastR.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace Ve04d168e.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem fork_past_stuck [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D₀ G : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hsup' : Supports (↑D₀ : Set 𝔸)
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)))
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u')
    (hKR : Known E D' (⟨T, FMap.single t (Tree.bind d fun x =>
      Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q) :
    StLe M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q) := by
  have hKu := Known.step hW (s := (D, _, q)) hK hstep
  have hSu := hG.step hstep
  obtain ⟨b, D₂, τ, rfl, hDD, hRF, hcont⟩ :=
    fork_past_runs hW hE hI hP hsem hloc htot hsup' hD hD₀ hK hG hstep
  refine StLe.of_runsFirst hW hE hsem hnb hRF hKu hSu (hGD.trans hDD) fun D₁ y p' hrun => ?_
  obtain ⟨Dr', hsub, hreach⟩ := hcont D₁ y p' hrun
  exact StLe.fewer hW hE hsem (StLe.of_reach hreach (StLe.fewer hW hE hsem (StLe.refl G _) hsub
    (Known.reach hW hreach (hKR.mono hD)))) hD hKR

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.fork_past_runs [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p :=
  LeR.of_pools_valid hW hv hv' fun E _ D₁ q t T o hD _ _ hK hK' hV hV' =>
    ⟨PoolLe.fork_past hW hE hI hP hsem hloc htot hv'.sup hD hK hK' hV.sound hV',
      StLe.stuck hW hE hsem (StLe.of_lead
        (oneLd_lead (D₀ := D₁)
          (Sw := fun u' v => Known E v.1 v.2.1 v.2.2 → StLe M sem E D₁ u' v)
          fun hD' hD₀ hK₁ hG₁ _ hstep hKv =>
            fork_past_stuck hW hE hI hP hsem hnb hloc htot hv'.sup hD' (hD.trans hD₀)
              (hD₀.trans hD') hK₁ hG₁ hstep hKv)
        (fun x v' hR _ _ hdx => by
          cases hR with
          | mk _ _ _ hS _ =>
            obtain ⟨z, -, hw⟩ := waits_of_dead_sound hS hdx (FMap.val_single_self _ _)
            rcases hw.kind with e | e | ⟨k, e⟩ <;> cases e)
        (fun u₁ v₁ hsw _ hv₁ => hsw (Known.reach hW hv₁ hK'))
        (OneLd.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hK hV.sound hV')) hK'⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.past_fork_runs [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeR M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p :=
  LeR.of_pools_valid hW hv' hv fun E _ D₁ q t T o hD _ _ hK hK' hV hV' => by
    obtain ⟨hRF, hcont⟩ :=
      Ve04d168e.SC.Pool.past_fork_runs hW hE hI hP hsem hloc htot hV' hD hK' hK hV.sound
    refine ⟨PoolLe.past_fork hW hE hI hP hsem hloc htot hD hK' hK hV' hV.sound,
      StLe.stuck hW hE hsem (StLe.of_runsFirst hW hE hsem hnb hRF hK hV.sound
        (Finset.Subset.refl D₁) fun D₂ y p' hrun => ?_) hK'⟩
    obtain ⟨Dτ₁, τ₁, h3, hreach', hLk⟩ := hcont D₂ y p' hrun
    have hK₂ := Known.reach hW hrun.srun.reach hK
    have hS₂ := hV.sound.reach hrun.srun.reach
    have hKτ := Known.reach hW hreach' hK'
    exact StLe.of_reach hreach' ((StLe.more hW hE hsem hK₂ hrun.names h3).trans
      (fork_late_stuck hW hE hsem hK.env (hS₂.mono h3) hKτ hLk))

end Ve04d168e.SC.Pool.Proofs

end SSA
