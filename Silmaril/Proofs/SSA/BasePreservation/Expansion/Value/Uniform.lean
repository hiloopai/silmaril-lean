module

public import Silmaril.SSA.BasePreservation.Expansion.Value.Defs

/-! Adapt the uniform side-condition argument from Silmaril's
`ConcurrentSyntax` to the pinned sequential judgment. -/

public section

namespace SSA.BasePreservation.Expansion.Value.Proofs

open Nom Ref BaseStructure SSA.Std SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {l : sig.LTy} {X : sig.CTy} {T : Specs (model N)} {E : EffAlg (model N)}

private def Checks : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} → RTm (model N) Γ l X → Prop
  | _, _, _, .let_ _ b => Checks b
  | _, _, _, .observe _ H _ => ∀ δ, (H.fam δ).Functional
  | _, _, _, _ => True

private theorem unrename (r : RTm (model N) Γ l X) (ρ : Ren Γ Δ)
    (h : Function.Surjective ((model N).renEnv ρ)) (hc : Checks (r.ren ρ)) : Checks r := by
  induction r generalizing Δ <;> try exact trivial
  case let_ ih =>
    refine ih ρ.lift ?_ hc
    rintro ⟨γ, a⟩
    obtain ⟨δ, rfl⟩ := h γ
    exact ⟨(δ, a), (model N).renEnv_lift ρ δ a⟩
  case observe =>
    intro γ
    obtain ⟨δ, rfl⟩ := h γ
    rw [← RTm.fam_ren]
    exact hc δ

private def Necessary : Judg (model N) E → Prop
  | .reg _ _ t P _ => ∀ γ w, w ∈ P.sat γ → Checks t
  | _ => True

private theorem necessary {j : Judg (model N) E} (d : Der T E j) : Necessary j := by
  induction d <;> try exact trivial
  all_goals try assumption
  all_goals intro γ w hw
  all_goals try exact trivial
  all_goals try assumption
  case bot => exact hw.elim
  case conseq he ih => exact ih γ w (he γ hw)
  case or a b => exact hw.elim (a γ w) (b γ w)
  case frameReg ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih γ p hp
  case roInv ih =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih γ p hp.1
  case exReg ih =>
    obtain ⟨a, ha⟩ := hw
    exact unrename _ Ren.wk (fun δ => ⟨(δ, a), (model N).renEnv_wk δ a⟩) (ih (γ, a) w ha)
  case let_ v _ _ _ ih => exact ih (γ, (model N).val v γ) w ⟨hw, rfl⟩

theorem functional_iff (v : Tm sig .pure Γ bit) (γ : (model N).env Γ) :
    ((test N v).fam γ).Functional ↔
      (model N).val v γ ≠ (model N).val (.inr .unit : Tm sig .pure Γ bit) γ := by
  constructor
  · intro h eq
    have he : (Sum.inl PUnit.unit : (model N).ty bit) = Sum.inr PUnit.unit :=
      h (join_emp (emp : Heap N)) (join_emp (emp : Heap N)) (Or.inr eq) (Or.inr eq)
    cases he
  · intro hn _ _ _ _ _ _ _ _ _ a b
    exact (a.resolve_right hn).trans (b.resolve_right hn).symm

private theorem probe_subst (v : Tm sig .pure Γ bit) (σ : Subst Γ Δ) :
    (probe N v).subst σ = probe N (v.subst σ) := by
  have e : (test N v).substS σ.lift = test N (v.subst σ) := by
    apply Assn.ext
    rintro ⟨δ, b⟩
    show (test N v).sat ((model N).substEnv σ.lift (δ, b)) = _
    rw [Model.substEnv_lift]
    simp only [test, Assn.or, Assn.wk, Assn.eqTop, Assn.eq, Assn.pure, Assn.map, Model.val_subst, Model.val]
  simp only [probe, RTm.subst, e, Tm.subst]

variable (N)

theorem under_let : Contract (expanded N) (reduced N) := by
  have h := RegBeta.let_ (.inl .unit) (probe N (.var .z) (Γ := [bit, .unit]))
  simp only [RTm.subst₁, probe_subst, Tm.subst, Subst.cons, Tm.up_pure] at h
  exact .let_ .unit (.reg h)

local macro "ok" : term => `(by unfold Regular; decide)

theorem reduced_total :
    On (specs N) (HeapTypicality.effects N) Regular
      (.reg .tot (.arr .unit .top .one) (reduced N) .emp Fx.one) := by
  refine .let_ ok (.subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.one.both Fx.one) ok ?_
    (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)))
  refine .conseq ok (.observe (𝓔 := HeapTypicality.effects N)
    (F := .emp) (ε := Fx.one) ok (.inl .unit) ?_ ?_) ?_
  · intro γ
    exact (functional_iff _ γ).mpr (by simp [Model.val])
  · exact .conseq ok (.app ok (.stoup ok) .unit (Fx.one_le _)) (fun _ _ _ => trivial)
  · exact fun _ w hw => ⟨w, emp, Or.inl rfl, rfl, join_emp w⟩

theorem no_typing (m : Mode) (L : LTyR (model N) [] (.arr .unit)) (P : Assn (model N) [])
    (h : ∃ γ w, w ∈ P.sat γ) (ε : E.E []) :
    ¬ Der T E (.reg m L (expanded N) P ε) := by
  obtain ⟨γ, w, hw⟩ := h
  intro d
  have g := necessary d γ w hw ((PUnit.unit, PUnit.unit), Sum.inr PUnit.unit)
  exact (functional_iff _ _).mp g (by simp only [Model.val, Model.var])

end SSA.BasePreservation.Expansion.Value.Proofs
