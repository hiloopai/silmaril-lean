module

public import Silmaril.SSA.BasePreservation.Expansion.Value.Thms

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local macro "ok" : term => `(by unfold Regular; decide)

open BasePreservation.Expansion.Value

/-- Use the inner redex of Expansion.Value as the entire region. -/
theorem let_reverse (N : Type) [DecidableEq N] [Infinite N] :
    ∃ (v : Tm sig .pure [.unit] bit) (r : RTm (model N) [bit, .unit] (.arr .unit) .reg)
      (L : LTyR (model N) [.unit] (.arr .unit)),
      On (specs N) (HeapTypicality.effects N) Regular (.reg .tot L (r.subst₁ v) .emp Fx.one) ∧
      ∀ μ δ, ¬ Der (specs N) (HeapTypicality.effects N) (.reg μ L (.let_ v r) .emp δ) := by
  let L : LTyR (model N) [] (.arr .unit) := .arr .unit .top .one
  let v : Tm sig .pure [.unit] bit := .inl .unit
  let r := probe N (Γ := [bit, .unit]) (.var .z)
  refine ⟨v, r, L.wk, ?_, ?_⟩
  · have eq : r.subst₁ v = probe N v := by
      unfold r probe RTm.subst₁
      simp only [RTm.subst, Tm.subst]
      congr 1
      apply Assn.ext
      rintro ⟨γ, b⟩
      simp only [Assn.substS, Assn.map]
      rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id]
      simp only [test, Assn.or, Assn.wk, Assn.eqTop, Assn.eq, Assn.pure, Assn.map, Model.val, Model.var]
    rw [eq]
    refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.one.both Fx.one) ok ?_
      (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))
    refine .conseq ok (.observe (𝓔 := HeapTypicality.effects N) (F := .emp) (ε := Fx.one) ok v ?_ ?_) ?_
    · intro γ; exact (functional_iff _ γ).mpr (by simp [v, Model.val])
    · exact .conseq ok (.app ok (.stoup ok) .unit (Fx.one_le _)) (fun _ _ _ => trivial)
    · exact fun _ w _ => ⟨w, emp, Or.inl rfl, rfl, join_emp w⟩
  · intro μ δ d
    apply no_typing (T := specs N) (E := HeapTypicality.effects N) N μ L .emp ⟨PUnit.unit, emp, rfl⟩ δ
    exact .let_ (.conseq d (fun _ _ h => h.1))

end SSA.BaseS7.Proofs
