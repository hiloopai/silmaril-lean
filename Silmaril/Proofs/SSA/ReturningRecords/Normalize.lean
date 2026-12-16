module

public import Silmaril.Proofs.SSA.ReturningRecords.Focus

/-! Normalize along an arbitrary finite returning path. All heap results
remain bound variables. Only sum tags guide the unfolding of control flow. -/

public section
namespace SSA.ReturningRecords.Proofs

open Ref SSA.Std RecordSaturation Silmaril.SSA.AssertionCompleteness
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {p : sig.CTy} {A B : sig.Ty}

private theorem plug (r : Reg sig (A :: Γ) l) (σ : Subst Γ Δ) (t : Lbl sig Δ k l)
    (v : ValTm Δ A) :
    ((r.subst σ.lift).ssubst t.wk).subst₁ v = (r.subst (σ.cons v)).ssubst t := by
  rw [LTm.ssubst_wk_subst₁, LTm.subst₁, LTm.subst_subst, Subst.lift_comp_cons, Subst.comp_id]

private theorem plug₂ (r : Reg sig (B :: A :: Γ) l) (σ : Subst Γ Δ) (t : Lbl sig Δ k l)
    (v : ValTm Δ A) (w : ValTm Δ B) :
    ((r.subst σ.lift.lift).ssubst t.wk.wk).subst₂ v w = (r.subst ((σ.cons v).cons w)).ssubst t := by
  rw [LTm.ssubst_wk_subst₂, LTm.subst₂, LTm.subst_subst, Subst.lift_comp_cons,
    Subst.lift_comp_cons, Subst.comp_id]

theorem simulate (u : LTm sig Γ l p) (ok : HeapProgram u) : Simulates N u := by
  induction u <;> intro Δ k γ σ t y hs hy
  case stoup =>
    intro x path
    cases path.of_ret
    exact hy.here
  case top => exact fun x => x.elim
  case fst a ih => exact fun x path => ih ok hs hy (.inl x) path
  case snd a ih => exact fun x path => ih ok hs hy (.inr x) path
  case pair a b f g =>
    intro x path
    cases x with
    | inl x => exact (f ok.1 hs hy x path).before (.fst_pair _ _)
    | inr x => exact (g ok.2 hs hy x path).before (.snd_pair _ _)
  case lam r ih =>
    intro x path v hv
    have e := LEqv.arr_beta ((r.subst σ.lift).ssubst t.wk) v
    rw [plug] at e
    exact (ih ok (Fits.cons hs hv) hy path).before e
  case fix a b f g =>
    intro x path
    obtain ⟨z, p, q⟩ := path.of_bind
    exact ((g ok.2.2).fix hs ((f ok.2.1).call hs hy q) p).here
  case app a v ih =>
    intro path
    exact ih ok hs hy _ path (v.subst σ) (Fits.value v hs)
  case let_ v r ih =>
    intro path
    have e := LEqv.let_beta (v.subst σ) ((r.subst σ.lift).ssubst t.wk)
    rw [plug] at e
    exact (ih ok (Fits.cons hs (Fits.value v hs)) hy path).before e
  case op f v r ih =>
    intro path
    obtain ⟨x, _, q⟩ := path.of_bind
    obtain ⟨s, he, e⟩ := ih ok.2 (Fits.result hs ok.1 x) (hy.ren Ren.wk) q
    exact ⟨.op f (v.subst σ) s, ⟨ok.1, he⟩, .op_congr f (.refl _) e⟩
  case letpair v r ih =>
    intro path
    obtain ⟨a, b, e, p, q⟩ := Fits.value v hs
    have d := LEqv.letpair_beta a b ((r.subst σ.lift.lift).ssubst t.wk.wk)
    rw [plug₂] at d
    exact (ih ok (Fits.cons (Fits.cons hs p) q) hy path).before ((LEqv.letpair_congr e (.refl _)).trans d)
  case case v r s f g =>
    intro path
    have hv := Fits.value v hs
    simp only [realize, RTm.den] at path
    cases z : (model N).val v γ with
    | inl =>
      rw [z] at hv path
      obtain ⟨x, e, p⟩ := hv
      have d := LEqv.case_beta_l x ((r.subst σ.lift).ssubst t.wk) ((s.subst σ.lift).ssubst t.wk)
      rw [plug] at d
      exact (f ok.1 (Fits.cons hs p) hy path).before ((LEqv.case_congr e (.refl _) (.refl _)).trans d)
    | inr =>
      rw [z] at hv path
      obtain ⟨x, e, p⟩ := hv
      have d := LEqv.case_beta_r x ((r.subst σ.lift).ssubst t.wk) ((s.subst σ.lift).ssubst t.wk)
      rw [plug] at d
      exact (g ok.2 (Fits.cons hs p) hy path).before ((LEqv.case_congr e (.refl _) (.refl _)).trans d)
  case abort v => exact ((model N).val v γ).elim
  case slet p a b f g =>
    cases p with
    | reg =>
      intro path
      obtain ⟨z, p, q⟩ := path.of_bind
      exact (g ok.2 hs ((f ok.1).call hs hy q) p).before (.slet_beta _ _)
    | lab =>
      intro x path
      obtain ⟨z, p, q⟩ := path.of_bind
      exact (g ok.2 hs ((f ok.1).call hs hy q) x p).before (.slet_beta _ _)

theorem normalize {r : Reg sig Γ l} {γ : (model N).env Γ} {σ : Subst Γ Δ}
    {w B y q} (ok : HeapProgram r) (h : Fits σ γ)
    (run : (model N).M.Exits ((realize (model N) r).den γ) w B y q) : Normalizes (r.subst σ) := by
  have exit : Ready (LTm.stoup (Γ := Δ)) y := by
    intro Θ ρ
    apply focus_of_straight
    simp only [LTm.ren, Straight, fragment]
  have n := simulate r ok h exit (Path.of_exit run)
  rwa [LTm.ssubst_stoup] at n

end SSA.ReturningRecords.Proofs
