module

public import Silmaril.SSA.NativeEquations.Defs

/-! # Reflection through a chosen exit in Neel Krishnaswami's label records -/

public section

namespace SSA.NativeEquations.Proofs

variable {S : Sig} {Γ L : Ctx S} {A : S.Ty}

/-- Fill unused exits by a computation already present at the interface. -/
private theorem retract (x : Var L A) (r : Reg S Γ (.arr A)) :
    ∃ t : Lbl S Γ (.arr A) (lty L), LEqv (LTm.proj x t) .stoup := by
  induction x with
  | z =>
    exact ⟨.pair (LTm.rcd _ fun _ _ => .lam r.wk) .stoup, .snd_pair _ _⟩
  | s y ih =>
    obtain ⟨t, ht⟩ := ih r
    exact ⟨.pair t (.lam r.wk), (LEqv.proj_congr y (.fst_pair _ _)).trans ht⟩

private theorem cancel (x : Var L A) (a : Tm S .imp Γ A)
    (t : Lbl S Γ (.arr A) (lty L)) (ht : LEqv (LTm.proj x t) .stoup) :
    LEqv ((send x a).tr.ssubst t) (a.C (.app .stoup (.var .z))) := by
  unfold send Rgn.tr Tm.C
  rw [Tm.Cren_ssubst]
  apply Tm.Cren_congr
  apply LEqv.app_congr _ (.refl _)
  rw [LTm.proj_ssubst, LTm.stoup_ssubst]
  simpa only [LTm.wk, LTm.proj_ren, LTm.ren] using ht.wk (B := A)

theorem send_reflects (x : Var L A) {a b : Tm S .imp Γ A}
    (h : Rgn.Eqv (send x a) (send x b)) : Eqv a b := by
  obtain ⟨t, ht⟩ := retract x (a.C (.app .stoup (.var .z)))
  exact Eqv.iff_C.mpr ((cancel x a t ht).symm.trans
    ((LEqv.ssubst_left h t).trans (cancel x b t ht)))

end SSA.NativeEquations.Proofs
