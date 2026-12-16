module

public import Silmaril.Proofs.SSA.BasePreservation.Escape.Names
public import Silmaril.Proofs.SSA.BasePreservation.Escape.Tuple

/-!
# Extract a failing region equation from a failure at any base judgment

Adapts the auxiliary schema and elimination argument of Silmaril's
`BaseStructure.Standard.producer_subst`. Every auxiliary equation
instance is discharged in the original empty axiom table.
-/

public section

namespace SSA.BasePreservation.Escape.Proofs

open Ref Nom SSA.Std BaseStructure BaseStructure.Standard SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {j : Site.J N}

theorem reapply (s : Site N) (σ : Subst s.Γ Δ) {ε : Fx}
    (hc : Proven (s.target σ ε)) (hb : ε.nb)
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) := by
  simp only [Site.equation, Site.left, Site.right, subst, ctx, statement, RTm.subst,
    csubst, subst_skip, subst_ren_wk_lift] at hl hr ⊢
  exact .replace (s.r.subst σ.lift) hc hb (fun _ => s.exactPre _) (subst_noChoice s.uniquePost σ)
    (fun x => ⟨x, rfl⟩) hl hr

theorem retype (s : Site N) (σ : Subst s.Γ Δ)
    (hn : ¬ Collision s.Q σ) (h : Proven (subst (heapSubst N) s.produce σ)) :
    Proven (s.target σ s.ε₀) := by
  unfold Site.target
  rw [← (commute_iff s.uniquePost σ).mpr hn]
  simp only [Site.produce, subst, ctx, csubst] at h
  exact h

private def schema (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { specs N with
    ax := fun L r t P => ∀ {Δ : Ctx sig} (σ : Subst _ Δ),
      Proven (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) (P.substS σ)) }

private abbrev Encoded (j : Site.J N) := On (schema N) (HeapTypicality.effects N) NoReplace j

private theorem eliminate (h : Der (schema N) (HeapTypicality.effects N) j) : Proven j := by
  induction h with
  | ax σ F he => exact .frameEq (he σ) F
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

private theorem ordinary {b : Rule} (hn : NoReplace b)
    (h : Step (specs N) (HeapTypicality.effects N) Encoded b j) : Encoded j := by
  cases h with
  | ax _ _ he => exact he.elim
  | _ => rule_by_tag SSA.BaseStructure.On <;> assumption

private theorem apply_subst (h : Encoded j) (σ : Subst (ctx j) Δ) :
    Proven (subst (heapSubst N) j σ) :=
  eliminate (toDer (on_subst (heapSubst N) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) h σ (fun e => (e rfl).elim)))

private theorem term_id {l : sig.LTy} {k : sig.CTy} (r : RTm (model N) Γ l k) :
    r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id]

private theorem use_schema (s : Site N)
    (h : ∀ {Δ : Ctx sig} (σ : Subst s.Γ Δ), Proven (subst (heapSubst N) s.equation σ)) :
    Encoded s.equation := by
  have e := On.ax (Sg := schema N) (𝓔 := HeapTypicality.effects N) (rules := NoReplace)
    (L₀ := s.L) (r := .slet (.lam s.r) s.c) (r' := statement s.P s.Q s.r) (P₀ := s.P.star s.F)
    (by unfold NoReplace; decide) (Subst.id s.Γ) .emp (@h)
  unfold Encoded Site.equation
  simpa only [LTyR.substS_id, Assn.substS_id, term_id, Std.star_emp, LTyR.star_emp] using e

private theorem encode (h : Covered j) : Encoded j := by
  induction h with
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | localExit s hidden _ _ _ ic il ir =>
    apply use_schema s
    intro Δ σ
    have hn : ¬ Collision s.Q σ := fun ⟨_, _, _, _, hw, hx, _, ha⟩ => ha (hidden _ _ _ hw hx)
    exact reapply s σ (retype s σ hn (apply_subst ic σ)) s.nb (apply_subst il σ) (apply_subst ir σ)
  | certified s h _ _ il ir =>
    apply use_schema s
    intro Δ σ
    obtain ⟨_, hn, hc⟩ := producer_exit σ s.exactPre h
    exact reapply s σ hc hn (apply_subst il σ) (apply_subst ir σ)

theorem covered_subst (h : Covered j) (σ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j σ) :=
  apply_subst (encode h) σ

theorem covered_der (h : Covered j) : Proven j := eliminate (toDer (encode h))

private theorem resolve_site (h : ¬ Nonempty (Obstruction N)) (s : Site N)
    (ic : Encoded s.produce) (il : Encoded s.left) (ir : Encoded s.right) : Encoded s.equation := by
  apply use_schema
  intro Δ τ
  apply subst_of_weaken (j := s.equation) _ τ
  intro A
  by_contra failed
  let σ := Subst.ofRen (Ren.wk (Γ := s.Γ) (A := A))
  have impossible (ε : Fx) (hb : ε.nb) (hc : Proven (s.target σ ε)) : False := by
    have e := reapply s σ hc hb (apply_subst il σ) (apply_subst ir σ)
    exact failed (wk_subst s.equation A ▸ e)
  have clash : Collision s.Q σ := by
    by_contra hn
    exact impossible s.ε₀ s.nb (retype s σ hn (apply_subst ic σ))
  have noCert : ¬ Producer s.Q s.c s.P := by
    intro hc
    obtain ⟨ε, hb, ht⟩ := producer_exit σ s.exactPre hc
    exact impossible ε hb ht
  have original : Proven s.equation := .replace s.r (eliminate (toDer ic)) s.nb s.exactPre s.uniquePost
    (fun x => ⟨x, rfl⟩) (eliminate (toDer il)) (eliminate (toDer ir))
  exact h ⟨⟨s, A, fun σ => apply_subst ic σ, fun σ => apply_subst il σ, fun σ => apply_subst ir σ,
    original, failed, clash, impossible, noCert⟩⟩

private theorem resolve (h : ¬ Nonempty (Obstruction N)) {b : Rule}
    (hs : Step (specs N) (HeapTypicality.effects N) Encoded b j) : Encoded j := by
  by_cases hn : b = .replace
  · subst b
    cases hs with
    | @replace Γ l L A P F Q c ε₀ ε₁ ε₂ r hc nb hp hq _ hl hr =>
      exact resolve_site h ⟨Γ, A, l, L, P, F, Q, c, r, ε₀, ε₁, ε₂, nb, hp, hq⟩ hc hl hr
  · exact ordinary hn hs

theorem obstruction_of_failure (d : Proven j) (A : sig.Ty) (failed : ¬ Proven (wk A j)) :
    Nonempty (Obstruction N) := by
  by_contra h
  have e : Encoded j := induction_step
    (fun _ _ _ hs => resolve h (step_mono (fun _ h => h.2) hs)) (toOn d)
  exact failed (wk_subst j A ▸ apply_subst e (Subst.ofRen (Ren.wk (A := A))))

end SSA.BasePreservation.Escape.Proofs
