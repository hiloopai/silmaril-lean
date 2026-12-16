module

public import Silmaril.Proofs.SSA.SSASharing.Size

/-! Exact sizes for the two copying clauses of Krishnaswami's original family. -/

public section

namespace SSA.Sharing.Proofs

variable {S : Sig} {Γ K : Ctx S} {L L' M : S.LTy}

private theorem blockSum_const (N : Ctx S) (n : Nat) :
    blockSum N (fun _ _ => n) = N.length * n := by
  induction N <;> simp only [blockSum, List.length_nil, List.length_cons, Nat.zero_mul,
    Nat.succ_mul, *]
  omega

private theorem blockSum_add (N : Ctx S) (f g : ∀ ⦃A⦄, Var N A → Nat) :
    blockSum N (fun _ x => f x + g x) = blockSum N f + blockSum N g := by
  induction N with
  | nil => rfl
  | cons A N ih =>
    simp only [blockSum]
    rw [ih (fun _ x => f (.s x)) (fun _ x => g (.s x))]
    omega

theorem fam_fix_size (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' M) M) :
    groupSize (LTm.fix s t).fam =
      (leaves M).length * (5 + groupSize t.fam + groupSize s.fam) := by
  simp only [groupSize, LTm.fam, LTm.back, Rgn.backFix, rgnSize, tmSize,
    rgnSize_lren, Rgn.LSubst.wk, rgnSize_ren, blockSum_const]
  congr 1
  omega

theorem fam_slet_size (s : Lbl S Γ L L') (t : Lbl S Γ L' M) :
    groupSize (LTm.slet s t).fam =
      groupSize t.fam + (leaves M).length * (1 + groupSize s.fam) := by
  have h ⦃A⦄ (x : Var (leaves M) A) :
      1 + rgnSize ((LTm.slet s t).fam x) = (1 + rgnSize (t.fam x)) + (1 + groupSize s.fam) := by
    simp only [groupSize, LTm.fam, LTm.back, Rgn.backSlet, Rgn.sletWh, rgnSize,
      rgnSize_lren, Rgn.LSubst.wk, rgnSize_ren]
    omega
  unfold groupSize
  simp only [h]
  rw [blockSum_add (leaves M) (fun _ x => 1 + rgnSize (t.fam x)) (fun _ _ => 1 + groupSize s.fam),
    blockSum_const]
  rfl

end SSA.Sharing.Proofs
