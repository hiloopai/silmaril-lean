module

public import Silmaril.SSA.Krishnaswami.Lex.Lets.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.Lets

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Lets.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- (Dist), ssa.md §2.6, for a sequence of lets: `(e; q) where W ≈ e; (q where W)`. -/
theorem Rgn.wh_plug {L N : Ctx S} : {Γ Δ : Ctx S} → (e : Lets S Γ Δ) → (q : Rgn S Δ (N ++ L)) →
    (W : Blocks S Γ L N) → Rgn.Eqv (.wh N (e.plug q) W) (e.plug (.wh N q (e.wkBlocks W))) :=
  @Rgn.proof_wh_plug S L N

/-- Steps 1 and 2 of (H2), ssa.md §4.3: `e; (τ where (W_C, W_B)) ≈ (e; (τ where W_B)) where W_C`,
when the blocks of `W_C` do not use the variables bound in `e` and do not jump to the labels
of `W_B`. -/
theorem Rgn.hoist_block {K N_B N_C : Ctx S} {Γ Δ : Ctx S} (e : Lets S Γ Δ)
    (τ : Rgn S Δ (N_B ++ (N_C ++ K))) (W_C : Blocks S Γ K N_C)
    (W_B : ∀ ⦃A : S.Ty⦄, Var N_B A → Rgn S (A :: Δ) (N_B ++ (N_C ++ K))) :
    Rgn.Eqv
      (e.plug (.wh (N_B ++ N_C) (τ.lren (Ren.assocInv N_B))
        (Rgn.catBlocks (fun _ x => (e.wkBlocks W_C x).lren (Ren.appR N_B)) W_B)))
      (.wh N_C (e.plug (.wh N_B τ W_B)) W_C) :=
  Rgn.proof_hoist_block e τ W_C W_B

/-- (H2), ssa.md §4.3, for regions.  The block `b` is `e; (τ_b where …)`, with siblings `W_R`.
On the left the blocks `W_C` are declared inside `b`, with the children `W_M` of `b`; on the
right they are siblings of `b`.  The blocks `W_C` do not use the parameter of `b` or the variables
that `e` binds, and they do not jump to `M`; `τ` and `W_R` do not jump to `C`. -/
theorem Rgn.hoist {Γ Δ K M C R : Ctx S} {B : S.Ty} (e : Lets S (B :: Γ) Δ)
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
          W_C)) :=
  Rgn.proof_hoist e τ W_R W_C τ_b W_M

end SSA
