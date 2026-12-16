module

public import Silmaril.Proofs.SSA.SSASharing.Size

/-! Size through Neel Krishnaswami's conversion of ANF to strict SSA. -/

public section

namespace SSA.Sharing.Proofs

open SSA.Ord

variable {S : Sig} {Γ K : Ctx S}

private theorem blockSum_append (N : Ctx S) (f : ∀ ⦃A⦄, Var (N ++ K) A → Nat) :
    blockSum (N ++ K) f =
      blockSum N (fun _ x => f x.appL) + blockSum K (fun _ x => f (Var.appR N x)) := by
  induction N with
  | nil => simp only [List.nil_append, blockSum, Var.appR, Nat.zero_add]
  | cons A N ih =>
    simp only [List.cons_append, blockSum, ih, Var.appL, Var.appR, Nat.add_assoc]

/-- Collecting a where-group into a strict terminator adds just its blocks. -/
theorem whS_size : {Γ K : Ctx S} → (N : Ctx S) → (b : SRgn S Γ (N ++ K)) →
    (W : ∀ ⦃A⦄, Var N A → SRgn S (A :: Γ) (N ++ K)) →
    rgnSize (b.whS N W).rgn = rgnSize b.rgn + blockSum N (fun _ x => 1 + rgnSize (W x).rgn)
  | _, _, N, .tmr M t V, W => by
      simp only [SRgn.whS, SRgn.rgn, rgnSize, Tmr.rgn_ren, rgnSize_ren, rgnSize_lren,
        blockSum_append, SRgn.rgn_catBlocks, Rgn.catBlocks_appL, Rgn.catBlocks_appR,
        SRgn.rgn_lren, Nat.add_assoc]
  | _, _, N, .let_ _ b, W | _, _, N, .pop _ _ b, W
  | _, _, N, .eop _ _ b, W | _, _, N, .letpair _ b, W => by
      simp only [SRgn.whS, SRgn.rgn, rgnSize, whS_size N b,
        SRgn.rgn_ren, rgnSize_ren, Nat.add_assoc]

theorem ssa_size (r : ARgn S Γ K) : rgnSize r.ssa.rgn ≤ 8 * rgnSize r.rgn := by
  induction r with
  | wh N r W ih ihW =>
    have g := blockSum_le_mul N (fun _ x => 1 + rgnSize (W x).ssa.rgn)
      (fun _ x => 1 + rgnSize (W x).rgn) 8 (by intro A x; have := ihW x; omega)
    simp only [ARgn.ssa, ARgn.rgn, rgnSize, whS_size]
    omega
  | br | let_ | pop | eop | abort | letpair | case =>
    simp only [ARgn.ssa, ARgn.rgn, SRgn.rgn, Tmr.rgn, Rgn.abort, blockSum,
      SRgn.caseBlocks, SRgn.rgn_lren, rgnSize_lren, rgnSize, Val.tm, tmSize]
    omega

end SSA.Sharing.Proofs
