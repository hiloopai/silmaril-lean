module

public import Silmaril.Proofs.SSA.HeapWeakening.Producer

/-! Adapt the auxiliary schema argument of Escape and HeapObservationCongruence.
At a recursive producer transport all three premises. If transport fails
somewhere in an unrestricted derivation, isolate a single replacement. -/

public section
namespace SSA.HeapWeakening.Proofs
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

theorem previous (h : HeapObservationCongruence.Checked j) : Checked j := by
  induction h with
  | infer hn hs _ ih => exact .infer hn hs ih
  | replace s path p _ _ a b => exact .finite s path p a b

theorem derive (h : Checked j) : WithHeap j := eliminate (toDer (encode h))

theorem substitute (h : Checked j) (σ : Subst (ctx j) Δ) : WithHeap (subst (heapSubst N) j σ) :=
  instanceAt (encode h) σ

theorem failure (d : WithHeap j) (A : sig.Ty) (bad : ¬ WithHeap (wk A j)) :
    ∃ (s : Site N) (Θ : Ctx sig) (σ : Subst s.Γ Θ),
      (∀ {Ξ} (τ : Subst s.Γ Ξ), WithHeap (subst (heapSubst N) s.produce τ) ∧
        WithHeap (subst (heapSubst N) s.left τ) ∧ WithHeap (subst (heapSubst N) s.right τ)) ∧
      WithHeap s.equation ∧ ¬ WithHeap (subst (heapSubst N) s.equation σ) ∧ Collision s.Q σ ∧
      ¬ ObservationRelay.Ready (ProducerTest.code s) (ObservationRelay.relay true s.c) := by
  by_contra no
  have resolve (s : Site N) (p : Encoded s.produce) (a : Encoded s.left) (b : Encoded s.right) :
      Encoded s.equation := by
    apply useSchema
    intro Θ σ
    by_contra h
    have k := site s σ
    have cannot : ¬ (ObservationRelay.Ready (ProducerTest.code s) (ObservationRelay.relay true s.c) ∨
        ¬ Collision s.Q σ) := fun ok => h (k ok (instanceAt p σ) (instanceAt a σ) (instanceAt b σ))
    have original : WithHeap s.equation := .replace s.r (eliminate (toDer p)) s.nb s.exactPre s.uniquePost
      (fun z => ⟨z, rfl⟩) (eliminate (toDer a)) (eliminate (toDer b))
    exact no ⟨s, Θ, σ, fun τ => ⟨instanceAt p τ, instanceAt a τ, instanceAt b τ⟩,
      original, h, Classical.byContradiction (fun c => cannot (.inr c)), fun r => cannot (.inl r)⟩
  have replay {r : Rule} {i : Site.J N}
      (hs : Step (RuleCorrespondence.baseSpecs N) (effects N) Encoded r i) : Encoded i := by
    by_cases eq : r = .replace
    · subst r
      cases hs with
      | @replace Γ l L B P F Q c ε₀ ε₁ ε₂ t hc nb hp hq _ hl hr =>
        exact resolve ⟨Γ, B, l, L, P, F, Q, c, t, ε₀, ε₁, ε₂, nb, hp, hq⟩ hc hl hr
    · exact ordinary eq hs
  have e : Encoded j := induction_step (fun _ _ _ hs => replay (step_mono (fun _ h => h.2) hs)) (toOn d)
  exact bad (wk_subst j A ▸ instanceAt e (Subst.ofRen (Ren.wk (A := A))))

open BaseRuleRepair

variable {Γ : Ctx sig} {A : sig.Ty} {l k : sig.LTy} {L : LTyR (model N) Γ l}
  {t u : RTm (model N) Γ l (.lab k)} {M V : LTyR (model N) Γ k} {B : LTyR (model N) (A :: Γ) k}

local notation "Typed" => TypedEquation (RuleCorrespondence.baseSpecs N) (effects N)

private theorem typed (e : Entry L t u M) : Typed L t u M :=
  ⟨derive e.left, derive e.right, derive e.equation⟩

private theorem reindex (e : Entry L t u M) (σ : Subst Γ Δ) :
    Typed (L.substS σ) (t.subst σ) (u.subst σ) (M.substS σ) := by
  refine ⟨?_, ?_, substitute e.equation σ⟩
  · simpa only [BaseStructure.subst, subst_set] using substitute e.left σ
  · simpa only [BaseStructure.subst, subst_set] using substitute e.right σ

private theorem add (e : Entry L t u M) (C : sig.Ty) : Typed (L.wk (A := C)) t.wk u.wk M.wk := by
  have h := reindex e (Subst.ofRen (Ren.wk (A := C)))
  simpa only [LTyR.substS_ofRen, ← LTyR.wk_eq_ren, ← wk_eq_subst] using h

theorem meet (a : Entry L t u M) (b : Entry L t u V) : Typed L t u (M.meet V) :=
  meet_entries (typed a) (typed b) (fun C _ => add a C) (fun C _ => add b C)

theorem ex (e : Entry L.wk t.wk u.wk B) : Typed L t u B.ex := by
  refine hide_entries (typed e) ?_
  intro C _
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := C))
  have h := reindex e σ.lift
  change Typed _ _ _ (B.substS σ.lift)
  simpa only [LTyR.substS_wk, subst_wk, σ, LTyR.substS_ofRen, ← LTyR.wk_eq_ren, ← wk_eq_subst] using h

end SSA.HeapWeakening.Proofs
