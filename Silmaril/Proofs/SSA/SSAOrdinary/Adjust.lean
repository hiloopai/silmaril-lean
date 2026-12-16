module

public import Silmaril.SSA.SSAOrdinary.Paper.Defs

/-! From the atomic basic blocks of equation 28 to the ordinary grammar. -/

public section

namespace SSA.Ord.Paper.Proofs

variable {S : Sig} {Γ L : Ctx S} {A : S.Ty} {ε : Eff}

private theorem var_of_test {a : Tm S ε Γ A} (h : isVar a) : ∃ x, a = .var x := by
  cases a <;> first | contradiction | exact ⟨_, rfl⟩

private theorem bind_eqv (a : Tm S ε Γ A) (h : atomic a) (s : SRgn S (A :: Γ) L) :
    Rgn.Eqv (bindAtomic a h s).rgn (.let_ a s.rgn) := by
  cases a with
  | var | unit => exact LEqv.refl _
  | eop p a =>
    obtain ⟨x, rfl⟩ := var_of_test (a := a) h
    simp only [bindAtomic, SRgn.rgn, Val.tm, Tm.up]
    exact .refl _
  | pop p a =>
    obtain ⟨x, rfl⟩ := var_of_test (a := a) h
    exact LEqv.refl _
  | inl a | inr a =>
    obtain ⟨x, rfl⟩ := var_of_test (a := a) h
    exact LEqv.refl _
  | pair a b =>
    have hb : isVar b := (Bool.and_eq_true_iff.mp h).2
    obtain ⟨x, rfl⟩ := var_of_test (a := a) (Bool.and_eq_true_iff.mp h).1
    obtain ⟨y, rfl⟩ := var_of_test (a := b) hb
    exact LEqv.refl _
  | abort a =>
    obtain ⟨x, rfl⟩ := var_of_test (a := a) h
    exact Rgn.initial x _ _
  | let_ | letpair | case | iter => contradiction

private theorem readTerm_eqv (t : Rgn S Γ L) (h : Terminator t) :
    Rgn.Eqv (readTerm t h).rgn t := by
  induction t with
  | br i a =>
    obtain ⟨x, rfl⟩ := var_of_test (a := a) h
    exact .refl _
  | case a r s ih ik =>
    obtain ⟨x, rfl⟩ := var_of_test h.1
    exact Rgn.Eqv.case_congr (.var (ε := .pure) x) (ih h.2.1) (ik h.2.2)
  | let_ | letpair | wh => contradiction

theorem adjust_eqv (s : Rgn S Γ L) (h : BasicForm true s) :
    Rgn.Eqv (adjust s h).rgn s := by
  induction s with
  | let_ a r ih =>
    exact (bind_eqv a h.1 _).trans (Rgn.Eqv.let_congr a (ih h.2))
  | letpair a r ih =>
    obtain ⟨x, rfl⟩ := var_of_test (a := a) h.1
    exact Rgn.Eqv.letpair_congr (.var (ε := .pure) x) (ih h.2)
  | wh N t W _ ih =>
    exact Rgn.Eqv.wh_congr (readTerm_eqv t h.1) (fun _ i => ih i (h.2 i))
  | br | case => contradiction

end SSA.Ord.Paper.Proofs
