module

public import Silmaril.SSA.SSAOrdinary.Paper.Defs

/-! Figure 23 restrictions and the typing part of Lemma 4.4. -/

public section

namespace SSA.Ord.Paper.Proofs

variable {named : Bool} {S : Sig} {Γ Δ K L : Ctx S} {ε : Eff} {A : S.Ty}

private theorem binaryRhs_var (x : Var Γ A) : binaryRhs named (.var (ε := ε) x) := by
  cases named <;> rfl

theorem isVar_atomic (a : Tm S ε Γ A) (h : isVar a) : atomic a := by
  cases a <;> simp_all [isVar, atomic]

theorem var_ren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) : isVar (a.ren ρ) = isVar a := by
  cases a <;> rfl

theorem atomic_ren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) : atomic (a.ren ρ) = atomic a := by
  cases a <;> simp only [Tm.ren, atomic, var_ren]

theorem normal_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) : NormalForm named (r.ren ρ) ↔ NormalForm named r := by
  induction r generalizing Δ <;> simp only [NormalForm, binaryRhs, Rgn.ren, atomic_ren, var_ren, *]

theorem normal_lren (r : Rgn S Γ L) (κ : Ren L K) : NormalForm named (r.lren κ) ↔ NormalForm named r := by
  induction r generalizing K <;> simp only [NormalForm, binaryRhs, Rgn.lren, *]

theorem term_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) : Terminator (r.ren ρ) ↔ Terminator r := by
  induction r generalizing Δ <;> simp only [Terminator, Rgn.ren, var_ren, *]

theorem term_lren (r : Rgn S Γ L) (κ : Ren L K) : Terminator (r.lren κ) ↔ Terminator r := by
  induction r generalizing K <;> simp only [Terminator, Rgn.lren, *]

theorem basic_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) : BasicForm named (r.ren ρ) ↔ BasicForm named r := by
  induction r generalizing Δ <;> simp only [BasicForm, binaryRhs, var_ren, Rgn.ren, atomic_ren, term_ren, *]

theorem basic_lren (r : Rgn S Γ L) (κ : Ren L K) : BasicForm named (r.lren κ) ↔ BasicForm named r := by
  induction r generalizing K <;> simp only [BasicForm, binaryRhs, Rgn.lren, term_lren, *]

theorem name_atom (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Rgn S (A :: Δ) L) (h : atomic a) :
    name a ρ r = .let_ (a.ren ρ) r := by
  cases a <;> first | rfl | contradiction | simp only [name, prefer, h, ↓reduceIte]

private theorem prefer_normal {a : Tm S ε Γ A} {ρ : Ren Γ Δ} {r : Rgn S (A :: Δ) L}
    {q : Rgn S Δ L} (h : NormalForm named r) (g : NormalForm named q) : NormalForm named (prefer a ρ r q) := by
  unfold prefer
  split
  · exact ⟨(atomic_ren _ _).trans (by assumption), h⟩
  · exact g

theorem name_normal (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Rgn S (A :: Δ) L) (h : NormalForm named r) :
    NormalForm named (name a ρ r) := by
  induction a generalizing Δ L with
  | var | unit => exact ⟨rfl, h⟩
  | pop _ _ ih | eop _ _ ih | inl _ ih | inr _ ih | abort _ ih =>
    exact prefer_normal h (ih _ _ ⟨rfl, (normal_ren _ _).mpr h⟩)
  | pair _ _ ih ik =>
    exact prefer_normal h (ih _ _ (ik _ _ ⟨rfl, (normal_ren _ _).mpr h⟩))
  | let_ _ _ ih ik => exact ih _ _ (ik _ _ ((normal_ren _ _).mpr h))
  | letpair _ _ ih ik => exact ih _ _ ⟨binaryRhs_var _, ik _ _ ((normal_ren _ _).mpr h)⟩
  | case _ _ _ ih il ir =>
    exact ih _ _ ⟨rfl, il _ _ ((normal_ren _ _).mpr h), ir _ _ ((normal_ren _ _).mpr h)⟩
  | iter _ _ ih ik =>
    apply ih
    refine ⟨rfl, ?_⟩
    intro B x
    cases x with
    | z => exact ik _ _ ⟨rfl, (normal_lren _ _).mpr ((normal_ren _ _).mpr h), rfl⟩
    | s x => exact nomatch x

theorem anf_normal (r : Rgn S Γ L) : NormalForm named (anf r) := by
  induction r with
  | br => exact name_normal _ _ _ rfl
  | let_ _ _ h => exact name_normal _ _ _ h
  | letpair _ _ h => exact name_normal _ _ _ ⟨binaryRhs_var _, (normal_ren _ _).mpr h⟩
  | case _ _ _ h g => exact name_normal _ _ _ ⟨rfl, (normal_ren _ _).mpr h, (normal_ren _ _).mpr g⟩
  | wh _ _ _ h g => exact ⟨h, g⟩

end SSA.Ord.Paper.Proofs
