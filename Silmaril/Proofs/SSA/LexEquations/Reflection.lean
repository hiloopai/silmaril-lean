module

public import Silmaril.SSA.LexEquations.Reflection.Defs

/-! New syntax restriction and reflection proofs for Neel Krishnaswami's readback. -/

public section

namespace SSA.LexEquations.Proofs

variable {S : Sig} {Γ L : Ctx S} {M : S.LTy}

private def PaperBack {Γ K : Ctx S} : (P : S.CTy) → Rgn.BackTy Γ K P → Prop
  | .reg, r => IsPaper r
  | .lab _, f => ∀ ⦃A : S.Ty⦄ x, IsPaper (f (A := A) x)

private theorem back_paper {P : S.CTy} (t : LTm S Γ M P) : PaperBack P t.back := by
  induction t with
  | stoup => exact fun _ _ => trivial
  | fst _ ih | snd _ ih => exact fun _ _ => ih _
  | @pair _ _ _ M₂ t s it is' =>
    intro A x
    refine Var.appCases (leaves M₂) (motive := fun x => IsPaper ((LTm.pair t s).back x)) ?_ ?_ x
    · intro y
      simpa only [LTm.back, Var.appCases_appL] using is' y
    · intro y
      simpa only [LTm.back, Var.appCases_appR] using it y
  | top => exact fun _ x => nomatch x
  | lam _ ih =>
    intro A x
    cases x with
    | z => exact ih
    | s y => nomatch y
  | fix _ _ i j =>
    exact fun _ _ => ⟨⟨trivial, fun _ x => ((j x).ren _).lren _⟩,
      fun _ x => ((i x).ren _).lren _⟩
  | app _ _ ih => exact (ih .z).subst _
  | let_ v _ ih | letpair v _ ih => exact ⟨Fragment.fits_up _ v, ih⟩
  | op _ v _ ih => exact ⟨⟨by simp, Fragment.fits_up _ v⟩, ih⟩
  | case v _ _ il ir => exact ⟨Fragment.fits_up _ v, il, ir⟩
  | abort => exact ⟨trivial, fun _ _ => trivial⟩
  | @slet _ _ _ P _ _ i j =>
    cases P with
    | reg => exact ⟨IsPaper.lren j _, fun _ x => (i x).lren _⟩
    | lab => exact fun _ y => ⟨(j y).lren _, fun _ x => ((i x).ren _).lren _⟩

theorem backRgn_paper (q : Reg S Γ M) : IsPaper q.backRgn :=
  back_paper q

theorem fam_paper {N : S.LTy} (t : Lbl S Γ M N) {A : S.Ty} (x : Var (leaves N) A) :
    IsPaper (t.fam x) :=
  back_paper t x

theorem readback_paper (q : Reg S Γ (lty L)) : IsPaper (readback q) :=
  (backRgn_paper q).lren _

theorem tr_readback (q : Reg S Γ (lty L)) : LEqv (readback q).tr q := by
  refine (Rgn.tr_lren _ _).trans ?_
  rw [← LTm.flat_lty]
  exact LTm.tr_back q

theorem reflection_iff (Γ L : Ctx S) :
    (∀ r s : Rgn S Γ L, IsPaper r → IsPaper s → Rgn.Eqv r s → RegionEq r s) ↔
      (∀ q q' : Reg S Γ (lty L), LEqv q q' → RegionEq (readback q) (readback q')) ∧
      (∀ r : Rgn S Γ L, IsPaper r → RegionEq (readback r.tr) r) := by
  constructor
  · intro reflect
    exact ⟨fun q q' h => reflect _ _ (readback_paper q) (readback_paper q')
        ((tr_readback q).trans (h.trans (tr_readback q').symm)),
      fun r hr => reflect _ _ (readback_paper r.tr) hr (Rgn.back_tr r)⟩
  · rintro ⟨preserve, split⟩ r s hr hs h
    exact (split r hr).symm.trans ((preserve _ _ h).trans (split s hs))

end SSA.LexEquations.Proofs
