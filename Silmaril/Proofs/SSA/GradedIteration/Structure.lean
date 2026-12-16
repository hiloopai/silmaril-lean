module

public import Silmaril.SSA.GradedIteration.Defs

public section

namespace Silmaril.Proofs.SSA.GradedIteration

open _root_.SSA _root_.SSA.GradedIteration Grades

universe g
variable {S : Sig} {G : Type g} [SemilatticeSup G] [OrderBot G] (d : Grades S G)
  {ε : Eff} {Γ Ξ : Ctx S} {A : S.Ty} {L M : S.LTy} {P : S.CTy}

@[simp] theorem direct_up (v : Tm S .pure Γ A) : d.direct (v.up (ε := ε)) = ⊥ := by
  fun_induction v.up (ε := ε) <;> simp [direct, *]

@[simp] theorem direct_ren (a : Tm S ε Γ A) (ρ : Ren Γ Ξ) :
    d.direct (a.ren ρ) = d.direct a := by
  induction a generalizing Ξ <;> simp [Tm.ren, direct, *]

@[simp] theorem direct_subst (a : Tm S ε Γ A) (σ : Subst Γ Ξ) :
    d.direct (a.subst σ) = d.direct a := by
  induction a generalizing Ξ <;> simp [Tm.subst, direct, *]

@[simp] theorem control_ren (t : LTm S Γ L P) (ρ : Ren Γ Ξ) :
    d.control (t.ren ρ) = d.control t := by
  induction t generalizing Ξ <;> simp [LTm.ren, Grades.control, *]

@[simp] theorem control_subst (t : LTm S Γ L P) (σ : Subst Γ Ξ) :
    d.control (t.subst σ) = d.control t := by
  induction t generalizing Ξ <;> simp [LTm.subst, Grades.control, *]

theorem control_pure {t : LTm S Γ L P} (h : LTm.Pure t) : d.control t = ⊥ := by
  induction h <;> simp [Grades.control, *]

private theorem direct_sletD (x : Tm S .imp (P.ext Γ) M.erase) (y : Tm S .imp (M.erase :: Γ) L.erase) :
    d.direct (LTm.sletD P x y) = d.direct x ⊔ d.direct y := by
  cases P <;> simp [direct, Tm.wk₁]

theorem direct_D (t : LTm S Γ L P) : d.direct t.D = d.control t := by
  induction t <;> simp [LTm.D, direct, Grades.control, Tm.wk₁, Tm.substTop, Tm.subst₁, direct_sletD, *]

theorem control_dispatch (v : Tm S .pure Γ M.erase) (t : Lbl S Γ L M) :
    d.control (LTm.dispatch M v t) ≤ d.control t := by
  induction M generalizing Γ with
  | arr A => exact le_rfl
  | top => exact bot_le
  | prod m n ih jh =>
    apply sup_le
    · simpa only [Grades.control, LTm.wk, control_ren] using ih (.var .z) (.fst t.wk)
    · simpa only [Grades.control, LTm.wk, control_ren] using jh (.var .z) (.snd t.wk)

theorem control_Cren {q : G} (a : Tm S ε Γ A) (ρ : Ren Γ Ξ) (r : Reg S (A :: Ξ) L)
    (ha : d.direct a ≤ q) (hr : d.control r ≤ q) : d.control (a.Cren ρ r) ≤ q := by
  induction a generalizing Ξ L q with
  | var | unit => simpa only [Tm.Cren, LTm.subst₁, control_subst] using hr
  | pop _ a ih | inl a ih | inr a ih =>
    apply ih _ _ ha
    simpa only [Grades.control, LTm.wk₁, control_ren] using hr
  | eop f a ih =>
    apply ih _ _ (le_sup_left.trans ha)
    exact sup_le (le_sup_right.trans ha) (by simpa only [LTm.wk₁, control_ren] using hr)
  | let_ a b ih jh | pair a b ih jh | letpair a b ih jh =>
    apply ih _ _ (le_sup_left.trans ha)
    apply jh _ _ (le_sup_right.trans ha)
    simpa only [Grades.control, LTm.wk₁, control_ren] using hr
  | abort a ih => exact ih _ _ ha bot_le
  | case a b c ih jh kh =>
    apply ih _ _ (le_sup_left.trans ha)
    apply sup_le
    · exact sup_le (jh _ _ (le_sup_left.trans (le_sup_right.trans ha)) bot_le)
        (kh _ _ (le_sup_right.trans (le_sup_right.trans ha)) bot_le)
    · simpa only [Grades.control, LTm.wk₁, control_ren] using hr
  | iter a b ih jh =>
    apply ih _ _ (le_sup_left.trans ha)
    apply sup_le
    · apply le_trans (d.loop.monotone ?_) (le_sup_right.trans ha)
      exact jh _ _ le_rfl (sup_le bot_le bot_le)
    · simpa only [Grades.control, LTm.wk₁, control_ren] using hr

theorem control_ssubst {q : G} (u : LTm S Γ M P) (t : Lbl S Γ L M)
    (hu : d.control u ≤ q) (ht : d.control t ≤ q) : d.control (u.ssubst t) ≤ q := by
  induction u generalizing L <;>
    simp only [LTm.ssubst, Grades.control, sup_le_iff, bot_le] at *
  all_goals first
    | assumption
    | solve_by_elim
    | simp_all [LTm.wk]

theorem pure_of_control (hop : ∀ f, d.cost f ≠ ⊥) (hloop : d.loop ⊥ ≠ ⊥)
    (t : LTm S Γ L P) (h : d.control t = ⊥) : LTm.Pure t := by
  have hn (x : G) : d.loop x ≠ ⊥ := fun e =>
    hloop (bot_unique ((d.loop.monotone bot_le).trans_eq e))
  induction t <;> simp only [Grades.control, sup_eq_bot_iff, hop, hn, false_and] at h
  all_goals constructor <;> simp_all

theorem pure_of_direct (hop : ∀ f, d.cost f ≠ ⊥) (hloop : d.loop ⊥ ≠ ⊥)
    (a : Tm S ε Γ A) (h : d.direct a = ⊥) : ∃ v : Tm S .pure Γ A, v.up = a := by
  have hn (x : G) : d.loop x ≠ ⊥ := fun e =>
    hloop (bot_unique ((d.loop.monotone bot_le).trans_eq e))
  induction a <;> simp only [direct, sup_eq_bot_iff, hop, hn, and_false] at h
  case var x => exact ⟨.var x, by simp [Tm.up]⟩
  case unit => exact ⟨.unit, by simp [Tm.up]⟩
  case pop p a ih =>
    obtain ⟨v, rfl⟩ := ih h
    exact ⟨.pop p v, by simp [Tm.up]⟩
  case inl a ih =>
    obtain ⟨v, rfl⟩ := ih h
    exact ⟨.inl v, by simp [Tm.up]⟩
  case inr a ih =>
    obtain ⟨v, rfl⟩ := ih h
    exact ⟨.inr v, by simp [Tm.up]⟩
  case abort a ih =>
    obtain ⟨v, rfl⟩ := ih h
    exact ⟨.abort v, by simp [Tm.up]⟩
  case pair a b ih jh =>
    obtain ⟨v, rfl⟩ := ih h.1
    obtain ⟨w, rfl⟩ := jh h.2
    exact ⟨.pair v w, by simp [Tm.up]⟩
  case let_ a b ih jh =>
    obtain ⟨v, rfl⟩ := ih h.1
    obtain ⟨w, rfl⟩ := jh h.2
    exact ⟨.let_ v w, by simp [Tm.up]⟩
  case letpair a b ih jh =>
    obtain ⟨v, rfl⟩ := ih h.1
    obtain ⟨w, rfl⟩ := jh h.2
    exact ⟨.letpair v w, by simp [Tm.up]⟩
  case «case» a b c ih jh kh =>
    obtain ⟨v, rfl⟩ := ih h.1
    obtain ⟨w, rfl⟩ := jh h.2.1
    obtain ⟨z, rfl⟩ := kh h.2.2
    exact ⟨.case v w z, by simp [Tm.up]⟩

end Silmaril.Proofs.SSA.GradedIteration
