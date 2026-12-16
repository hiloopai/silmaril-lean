module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Refine

/-!
# Weakening through one-name replacement

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

variable {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}

/-- Apply any base rule except replacement to premises in the restricted system. -/
theorem step {c : Rule} (hc : c ≠ .replace)
    (h : Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) WithProducers c j) : WithProducers j :=
  .infer hc h (fun _ x => x)

/-- The system includes the previous positive weakening theorem's entire fragment. -/
theorem of_noReplace (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace j) :
    WithProducers j :=
  induction_step (fun _ _ hn hs => .infer hn hs (fun _ h => h.2)) h

/-- Forget the producer restriction. -/
theorem producer_der (h : WithProducers j) : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) j := by
  induction h with
  | infer _ hs _ ih => exact toDer (stepOn trivial (step_mono (fun _ h => toOn (ih _ h)) hs))
  | replace r hb hp hq _ _ hl hr =>
    cases hb with
    | block _ h hn => exact .replace r h hn hp hq (fun x => ⟨x, rfl⟩) hl hr
    | heap h hn => exact .replace r (toDer h) hn hp hq (fun x => ⟨x, rfl⟩) hl hr

-- The auxiliary region schema contains only equations for which we already
-- have standard derivations of every instance. It lets us reuse the existing
-- induction for the other 122 rules. Eliminate every instance before returning.
private def instances (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Specs (Std.model 𝔸) :=
  { Std.specs 𝔸 with
    ax := fun L r t P => ∀ {Δ : Ctx Std.sig} (σ : Subst _ Δ),
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
        (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) (P.substS σ)) }

private theorem eliminate (h : Der (instances 𝔸) (HeapTypicality.effects 𝔸) j) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) j := by
  induction h with
  | ax σ F he => exact .frameEq (he σ) F
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

private theorem ordinary {c : Rule} (hn : NoReplace c)
    (h : Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
      (On (instances 𝔸) (HeapTypicality.effects 𝔸) NoReplace) c j) :
    On (instances 𝔸) (HeapTypicality.effects 𝔸) NoReplace j := by
  cases h with
  | ax _ _ he => exact he.elim
  | _ => rule_by_tag SSA.BaseStructure.On <;> assumption

private theorem apply_subst {Δ : Ctx Std.sig}
    (h : On (instances 𝔸) (HeapTypicality.effects 𝔸) NoReplace j) (σ : Subst (ctx j) Δ) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (subst (heapSubst 𝔸) j σ) :=
  eliminate (toDer (on_subst (heapSubst 𝔸) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) h σ (fun e => (e rfl).elim)))

private theorem term_id {l : Std.sig.LTy} {k : Std.sig.CTy} (r : RTm (Std.model 𝔸) Γ l k) :
    r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id]

private theorem use_instances {l : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
    {r s : RTm (Std.model 𝔸) Γ l .reg} {P : Assn (Std.model 𝔸) Γ}
    (h : (instances 𝔸).ax L r s P) :
    On (instances 𝔸) (HeapTypicality.effects 𝔸) NoReplace (.eqReg L r s P) := by
  have e := On.ax (Sg := instances 𝔸) (𝓔 := HeapTypicality.effects 𝔸) (rules := NoReplace)
    (by unfold NoReplace; decide) (Subst.id Γ) .emp (@h)
  simpa only [LTyR.substS_id, Assn.substS_id, term_id, Std.star_emp, LTyR.star_emp] using e

private theorem encode (h : WithProducers j) :
    On (instances 𝔸) (HeapTypicality.effects 𝔸) NoReplace j := by
  induction h with
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | replace r hb hp hq _ _ il ir =>
    apply use_instances
    intro Δ σ
    have hl := apply_subst il σ
    have hr := apply_subst ir σ
    obtain ⟨_, hn, hc⟩ := producer_exit σ hp hb
    simp only [subst, ctx, statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift] at hl hr ⊢
    exact .replace (r.subst σ.lift) hc hn (fun _ => hp _) (subst_noChoice hq σ)
      (fun x => ⟨x, rfl⟩) hl hr

/-- Simultaneous substitution through one-name replacement for all four judgments.
No hypothesis on the supports of the two environments is needed. -/
theorem producer_subst {Δ : Ctx Std.sig} (h : WithProducers j) (σ : Subst (ctx j) Δ) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (subst (heapSubst 𝔸) j σ) :=
  apply_subst (encode h) σ

/-- S2 under the original allocation contract. The new variable can carry arbitrary names. -/
theorem producer_wk (h : WithProducers j) (A : Std.sig.Ty) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (wk A j) :=
  eliminate (toDer (weaken (heapSubst 𝔸) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) (fun e => e rfl) (encode h) A))

end SSA.BaseStructure.Standard.Proofs
