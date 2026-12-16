module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkPast.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolStLe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkPastR.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Late

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X} {G : Finset 𝔸}

theorem proof_fork_late_stuck (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hS : Sound M sem E u)
    (hKv : Known E v.1 v.2.1 v.2.2) (h : LkRel M sem E G t P Q κ u v) : StLe M sem E G u v :=
  StLe.of_lead
    (lk_lead_sound hW hE hsem hN
      (Sw := fun u₁ v₁ => Known E v₁.1 v₁.2.1 v₁.2.2 → StLe M sem E G u₁ v₁)
      fun hK hG hπ hD' hKv' => StLe.rename hW hE hsem hN hK hG hπ ∅
        (by rw [Finset.union_empty]; exact hD') hKv')
    (fun x v' hR hr _ hdx => by
      cases hR with
      | mk hD' haD' hG hD₀ haD₀ hK hone hpc hM hfit =>
        obtain ⟨z, -, hw⟩ := waits_of_dead_sound (hS.reach hr) hdx hM.thr_s
        rcases hw.kind with e | e | ⟨k, e⟩ <;> cases e)
    (fun u₁ v₁ hsw _ hv₁ => hsw (Known.reach hW hv₁ hKv)) h

end Late

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_fork_past_stuck [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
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
        q) u')
    (hKR : Known E D' (⟨T, FMap.single t (Tree.bind d fun x =>
      Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q) :
    StLe M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q) := by
  have hKu := Known.step hW (s := (D, _, q)) hK hstep
  have hSu := hG.step hstep
  obtain ⟨b, D₂, τ, rfl, hDD, hRF, hcont⟩ :=
    fork_past_runs hW hE hI hP hsem hloc htot hs' hD hD₀ hK hG hstep
  refine StLe.of_runsFirst hW hE hsem hnb hRF hKu hSu (hGD.trans hDD) fun D₁ y p' hrun => ?_
  obtain ⟨Dr', hsub, hreach⟩ := hcont D₁ y p' hrun
  exact StLe.fewer hW hE hsem (StLe.of_reach hreach (StLe.fewer hW hE hsem (StLe.refl G _) hsub
    (Known.reach hW hreach (hKR.mono hD)))) hD hKR

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.proof_fork_past [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p :=
  LeR.of_leS_pools hW (fun _ _ _ => subset_rfl)
    (LeSRev.fork_past hW hE hI hP hsem hloc htot hs hs')
    fun E _ D₁ q t T o hD _ _ hK hK' hG _ =>
      StLe.stuck hW hE hsem (StLe.of_lead
        (oneLd_lead_sound (D₀ := D₁)
          (Sw := fun u' v => Known E v.1 v.2.1 v.2.2 → StLe M sem E D₁ u' v)
          fun hD' hD₀ hK₁ hG₁ hstep hKv =>
            proof_fork_past_stuck hW hE hI hP hsem hnb hloc htot hs' hD' (hD.trans hD₀)
              (hD₀.trans hD') hK₁ hG₁ hstep hKv)
        (fun x v' hR _ _ hdx => by
          cases hR with
          | mk _ _ _ hS =>
            obtain ⟨z, -, hw⟩ := waits_of_dead_sound hS hdx (FMap.val_single_self _ _)
            rcases hw.kind with e | e | ⟨k, e⟩ <;> cases e)
        (fun u₁ v₁ hsw _ hv₁ => hsw (Known.reach hW hv₁ hK'))
        (OneLdSound.mk (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hK hG)) hK'

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.proof_past_fork [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeR M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p :=
  LeR.of_leS_pools hW (fun _ _ _ => subset_rfl)
    (LeSRev.past_fork_noAct hW hE hI hP hsem hloc htot hs hs')
    fun E _ D₁ q t T o hD _ hF hK hK' hG _ => by
      obtain ⟨hRF, hcont⟩ := past_fork_runs hW hE hI hP hsem hloc htot hs hD hK' hK hG
        ((fits_one_iff (c' := Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))).1 hF)
      refine StLe.stuck hW hE hsem (StLe.of_runsFirst hW hE hsem hnb hRF hK hG
        (Finset.Subset.refl D₁) fun D₂ y p' hrun => ?_) hK'
      obtain ⟨Dτ₁, τ₁, h3, hreach', hLk⟩ := hcont D₂ y p' hrun
      have hK₂ := Known.reach hW hrun.srun.reach hK
      have hS₂ := hG.reach hrun.srun.reach
      have hKτ := Known.reach hW hreach' hK'
      exact StLe.of_reach hreach' ((StLe.more hW hE hsem hK₂ hrun.names h3).trans
        (proof_fork_late_stuck hW hE hsem hK.env (hS₂.mono h3) hKτ hLk))

end Pool

end SSA
