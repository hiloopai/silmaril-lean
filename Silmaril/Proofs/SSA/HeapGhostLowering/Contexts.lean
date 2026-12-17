module

public import Silmaril.Proofs.SSA.HeapGhostLowering.Producer

/-! Use the same auxiliary schemas as HeapWeakening to reindex
all other rules. No extension survives elimination. -/

public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} {j : Site.J N}

private def schema (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { RuleCorrespondence.baseSpecs N with
    ax := fun L r t P => (RuleCorrespondence.baseSpecs N).ax L r t P ∨
      ∀ {Δ : Ctx sig} (σ : Subst _ Δ), WithHeap (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) (P.substS σ)) }

private abbrev Encoded (j : Site.J N) := On (schema N) (effects N) NoReplace j

private theorem eliminate (h : Der (schema N) (effects N) j) : WithHeap j := by
  induction h with
  | ax σ F e => exact e.elim (fun a => .ax σ F a) (fun a => .frameEq (a σ) F)
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

private theorem ordinary {b : Rule} (hn : NoReplace b)
    (h : Step (RuleCorrespondence.baseSpecs N) (effects N) Encoded b j) : Encoded j := by
  cases h with
  | ax σ F e => exact .ax hn σ F (.inl e)
  | _ => rule_by_tag SSA.BaseStructure.On <;> assumption

private theorem instanceAt (h : Encoded j) (σ : Subst (ctx j) Δ) : WithHeap (subst (heapSubst N) j σ) :=
  eliminate (toDer (on_subst (heapSubst N) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) h σ (fun e => (e rfl).elim)))

private theorem useSchema (s : Site N)
    (h : ∀ {Θ} (σ : Subst s.Γ Θ), WithHeap (subst (heapSubst N) s.equation σ)) : Encoded s.equation := by
  have e := On.ax (Sg := schema N) (𝓔 := effects N) (rules := NoReplace)
    (L₀ := s.L) (r := .slet (.lam s.r) s.c) (r' := statement s.P s.Q s.r) (P₀ := s.P.star s.F)
    (by unfold NoReplace; decide) (Subst.id s.Γ) .emp (.inr (@h))
  unfold Encoded Site.equation
  simpa only [LTyR.substS_id, Assn.substS_id, RuleCorrespondence.subst_identity, Std.star_emp, LTyR.star_emp] using e

private theorem encode (h : Checked j) : Encoded j := by
  induction h with
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | replace s ok _ _ _ c a b =>
    exact useSchema s fun σ => site s σ (ok.imp_right fun h => h.avoids σ)
      (instanceAt c σ) (instanceAt a σ) (instanceAt b σ)
  | finite s path p _ _ a b =>
    exact useSchema s fun σ => HeapObservationCongruence.site s σ path p (instanceAt a σ) (instanceAt b σ)

theorem previous (h : HeapWeakening.Checked j) : Checked j := by
  induction h with
  | infer hn hs _ ih => exact .infer hn hs ih
  | replace s ok _ _ _ p a b =>
    exact .replace s (ok.imp_left fun e => ⟨s.c, .refl, e⟩) p a b
  | finite s path p _ _ a b => exact .finite s path p a b

theorem derive (h : Checked j) : WithHeap j := eliminate (toDer (encode h))

theorem substitute (h : Checked j) (σ : Subst (ctx j) Δ) : WithHeap (subst (heapSubst N) j σ) :=
  instanceAt (encode h) σ

end SSA.HeapGhostLowering.Proofs
