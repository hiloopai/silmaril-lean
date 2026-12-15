module

public import Silmaril.SSA.Krishnaswami.Lex.Lets.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Lets.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

theorem Rgn.proof_wh_plug {L N : Ctx S} : {Γ Δ : Ctx S} → (e : Lets S Γ Δ) → (q : Rgn S Δ (N ++ L)) →
    (W : Blocks S Γ L N) → Rgn.Eqv (.wh N (e.plug q) W) (e.plug (.wh N q (e.wkBlocks W)))
  | _, _, .nil, _, _ => Rgn.Eqv.refl _
  | _, _, .let_ a e, q, W =>
      (Rgn.wh_let a (e.plug q) W).trans (Rgn.Eqv.let_congr a (Rgn.proof_wh_plug e q _))
  | _, _, .letpair a e, q, W =>
      (Rgn.wh_letpair a (e.plug q) W).trans (Rgn.Eqv.letpair_congr a (Rgn.proof_wh_plug e q _))

theorem Rgn.proof_hoist_block {K N_B N_C : Ctx S} {Γ Δ : Ctx S} (e : Lets S Γ Δ)
    (τ : Rgn S Δ (N_B ++ (N_C ++ K))) (W_C : Blocks S Γ K N_C)
    (W_B : ∀ ⦃A : S.Ty⦄, Var N_B A → Rgn S (A :: Δ) (N_B ++ (N_C ++ K))) :
    Rgn.Eqv
      (e.plug (.wh (N_B ++ N_C) (τ.lren (Ren.assocInv N_B))
        (Rgn.catBlocks (fun _ x => (e.wkBlocks W_C x).lren (Ren.appR N_B)) W_B)))
      (.wh N_C (e.plug (.wh N_B τ W_B)) W_C) :=
  (e.plug_congr (Rgn.wh_fuse_a τ (e.wkBlocks W_C) W_B).symm).trans
    (Rgn.proof_wh_plug e (.wh N_B τ W_B) W_C).symm

theorem Rgn.proof_hoist {Γ Δ K M C R : Ctx S} {B : S.Ty} (e : Lets S (B :: Γ) Δ)
    (τ : Rgn S Γ ((B :: R) ++ K))
    (W_R : ∀ ⦃A : S.Ty⦄, Var R A → Rgn S (A :: Γ) ((B :: R) ++ K))
    (W_C : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: Γ) (C ++ ((B :: R) ++ K)))
    (τ_b : Rgn S Δ (M ++ (C ++ ((B :: R) ++ K))))
    (W_M : ∀ ⦃A : S.Ty⦄, Var M A → Rgn S (A :: Δ) (M ++ (C ++ ((B :: R) ++ K)))) :
    Rgn.Eqv
      (.wh (B :: R) τ (Rgn.consBlocks
        (e.plug (.wh (M ++ C) (τ_b.lren (Ren.assocInv M))
          (Rgn.catBlocks
            (fun _ c => (e.wkBlocks (fun _ c => (W_C c).ren Ren.wk.lift) c).lren (Ren.appR M))
            W_M)))
        W_R))
      (.wh (C ++ (B :: R)) ((τ.lren (Ren.appR C)).lren (Ren.assocInv C))
        (Rgn.catBlocks
          (Rgn.consBlocks (e.plug (.wh M τ_b W_M)) fun _ r => (W_R r).lren (Ren.appR C))
          W_C)) := by
  refine Rgn.Eqv.trans (Rgn.Eqv.wh_congr (Rgn.Eqv.refl _) fun A x => ?_)
    (Rgn.wh_fuse_b τ
      (Rgn.consBlocks (e.plug (.wh M τ_b W_M)) fun _ r => (W_R r).lren (Ren.appR C)) W_C)
  cases x with
  | z => exact Rgn.proof_hoist_block e τ_b (fun _ c => (W_C c).ren Ren.wk.lift) W_M
  | s r => exact (Rgn.wh_dead (W_R r) _).symm

end SSA
