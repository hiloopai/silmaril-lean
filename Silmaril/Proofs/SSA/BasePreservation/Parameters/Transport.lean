module

public import Silmaril.Proofs.SSA.BasePreservation.Parameters.Agreement

/-!
# Reindexing parameterized replacement

Composition acts on the arguments, both endpoint proofs and the continuation.
For the other rules reuse base substitution via the equation-schema technique
of Silmaril's `BaseStructure.Standard.producer_subst`.
-/

public section

namespace SSA.BasePreservation.Parameters.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ Θ : Ctx sig}
  {j : Site.J N} {p : Code N Γ} {b : Rule}

private theorem term_id {l : sig.LTy} {X : sig.CTy} (r : RTm (model N) Γ l X) :
    r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id]

theorem left_subst (a : Call p Δ) (σ : Subst Δ Θ) (d e : Fx) :
    subst (heapSubst N) (a.site d e).left σ = ((a.subst σ).site d e).left := by
  simp only [Call.site, Call.subst, Site.left, subst, ctx, RTm.subst, csubst, subst_subst,
    Assn.substS_substS]
  rfl

theorem right_subst (a : Call p Δ) (σ : Subst Δ Θ) (d e : Fx) :
    subst (heapSubst N) (a.site d e).right σ = ((a.subst σ).site d e).right := by
  simp only [Call.site, Call.subst, Site.right, subst, ctx, statement_subst, csubst,
    Assn.substS_substS, Subst.lift_comp]
  rfl

theorem equation_subst (a : Call p Δ) (σ : Subst Δ Θ) (d e : Fx) :
    subst (heapSubst N) (a.site d e).equation σ = ((a.subst σ).site d e).equation := by
  simp only [Call.site, Call.subst, Site.equation, subst, RTm.subst, statement_subst, csubst,
    subst_subst, Assn.substS_substS, Subst.lift_comp]

theorem inference (hs : Step (specs N) (HeapTypicality.effects N) Checked b j) : Checked j := by
  by_cases hn : b = .replace
  · subst b
    cases hs with
    | @replace Γ l L A P F Q c ε₀ ε₁ ε₂ r hc nb hp hq _ hl hr =>
      let p : Code N Γ := ⟨A, P, Q, c, ε₀, nb, hp, hq⟩
      let a : Call p Γ := ⟨Subst.id Γ, l, L, F, r⟩
      have f := Checked.applyCode a ε₁ ε₂ hc
      simp only [Call.site, a, p, Site.left, Site.right, Site.equation,
        Subst.lift_id, Assn.substS_id, term_id] at f
      exact f hl hr
  · exact .infer hn hs (fun _ h => h)

theorem embed (h : Proven j) : Checked j :=
  induction_step (fun _ _ _ hs => inference (step_mono (fun _ h => h.2) hs)) (toOn h)

-- Auxiliary equations must be valid and have syntactic proofs of every
-- instance. This is an induction invariant. The public rule has neither premise.
private def schema (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { specs N with
    ax := fun L r t P => EqReg L r t P ∧ ∀ {Δ : Ctx sig} (σ : Subst _ Δ),
      Checked (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) (P.substS σ)) }

private abbrev Encoded (j : Site.J N) := On (schema N) (HeapTypicality.effects N) NoReplace j

private theorem valid (h : Encoded j) : j.Valid :=
  Der.sound (Sg := schema N) Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ e => e.1) (toDer h)

private theorem eliminate_step (hs : Step (schema N) (HeapTypicality.effects N) Checked b j) : Checked j := by
  by_cases hn : b = .ax
  · subst b
    cases hs with
    | ax σ F he => exact inference (.frameEq (he.2 σ) F)
  · apply inference (b := b)
    cases hs with
    | ax => exact (hn rfl).elim
    | _ => rule_by_tag SSA.BaseStructure.Step <;> assumption

private theorem eliminate (h : Encoded j) : Checked j :=
  induction_step (fun _ _ _ hs => eliminate_step (step_mono (fun _ h => h.2) hs)) h

private theorem reindex (h : Encoded j) (σ : Subst (ctx j) Δ) :
    Checked (subst (heapSubst N) j σ) :=
  eliminate (on_subst (heapSubst N) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) h σ (fun e => (e rfl).elim))

private theorem ordinary (hn : NoReplace b)
    (h : Step (specs N) (HeapTypicality.effects N) Encoded b j) : Encoded j := by
  cases h with
  | ax _ _ he => exact he.elim
  | _ => rule_by_tag SSA.BaseStructure.On <;> assumption

private theorem use_schema (s : Site N) (h : s.equation.Valid)
    (h' : ∀ {Δ : Ctx sig} (σ : Subst s.Γ Δ), Checked (subst (heapSubst N) s.equation σ)) :
    Encoded s.equation := by
  have e := On.ax (Sg := schema N) (𝓔 := HeapTypicality.effects N) (rules := NoReplace)
    (L₀ := s.L) (r := .slet (.lam s.r) s.c) (r' := statement s.P s.Q s.r) (P₀ := s.P.star s.F)
    (by unfold NoReplace; decide) (Subst.id s.Γ) .emp ⟨h, @h'⟩
  unfold Encoded Site.equation
  simpa only [LTyR.substS_id, Assn.substS_id, term_id, Std.star_emp, LTyR.star_emp] using e

private theorem encode (d : Checked j) : Encoded j := by
  induction d with
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | applyCode a δ δ' hc _ _ ic il ir =>
    apply use_schema
    · exact ⟨ValidReg.none (valid il), ValidReg.none (valid ir), agree a (valid ic)⟩
    · intro Θ σ
      rw [equation_subst a σ δ δ']
      exact .applyCode (a.subst σ) δ δ' hc (left_subst a σ δ δ' ▸ reindex il σ)
        (right_subst a σ δ δ' ▸ reindex ir σ)

theorem sound (d : Checked j) : j.Valid := valid (encode d)

theorem substitute (d : Checked j) (σ : Subst (ctx j) Δ) :
    Checked (subst (heapSubst N) j σ) := reindex (encode d) σ

end SSA.BasePreservation.Parameters.Proofs
