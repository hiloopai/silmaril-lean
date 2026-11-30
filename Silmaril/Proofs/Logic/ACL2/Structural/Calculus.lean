module

public import Silmaril.Logic.ACL2.Structural.Defs
public import Silmaril.Logic.ACL2.Standard.Objects.CdrSize

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Structural

open CategoryTheory Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Structural Silmaril.Logic.ACL2.Standard

variable {S T : Signature} {n : Nat} {Γ Δ : Set (Sentence S)}
  {locals : List (Term S n)} {t : Term S n}

theorem objectLaws : Laws objectPrimitives where
  wellFounded := by
    refine Subrelation.wf ?_ (measure objectCdrSize.size).wf
    intro a b h
    rcases h with ⟨hc, rfl⟩
    exact objectCdrSize.cdr_lt b hc
  reconstruct x h :=
    (Object.cons_car_cdr (x : Object)).trans (ite_eq_left (show x.consp = true from h))

theorem bind (h : Proof Γ locals t) (f : ∀ p ∈ Γ, Proof Δ [] p.term) :
    Proof Δ locals t := by
  induction h with
  | global hp => exact f _ hp
  | specialize s _ ih => exact .specialize s ih
  | localHyp hp => exact .localHyp hp
  | weak Λ h _ ih => exact .weak Λ h ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr body lhs rhs _ ih => exact .congr body lhs rhs ih
  | eqMp _ _ ih₁ ih₂ => exact .eqMp ih₁ ih₂
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | impliesIntro _ ih => exact .impliesIntro ih
  | carCdrElim _ ih => exact .carCdrElim ih
  | cdrInduction i t _ _ ih₁ ih₂ => exact .cdrInduction i t ih₁ ih₂

theorem map (σ : S ⟶ T) (h : Proof Γ locals t) :
    Proof (Sentence.map σ '' Γ) (locals.map (Term.map σ)) (t.map σ) := by
  induction h with
  | global hp => exact .global (p := (Sentence.map σ _)) ⟨_, hp, rfl⟩
  | specialize s _ ih =>
    simpa only [Term.map_subst] using Proof.specialize (locals := List.map (Term.map σ) _)
      (fun i => (s i).map σ) ih
  | localHyp hp => exact .localHyp (List.mem_map_of_mem hp)
  | weak Λ h _ ih =>
    apply Proof.weak (Sentence.map σ '' Λ) (h.map σ)
    rintro _ ⟨q, hq, rfl⟩
    exact ih q hq
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr body lhs rhs _ ih =>
    simpa only [Term.map, Term.map_subst] using Proof.congr (body.map σ)
      (fun i => (lhs i).map σ) (fun i => (rhs i).map σ) ih
  | eqMp _ _ ih₁ ih₂ => exact .eqMp ih₁ ih₂
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | impliesIntro _ ih => exact .impliesIntro ih
  | carCdrElim _ ih => exact .carCdrElim ih
  | cdrInduction i t _ _ ih₁ ih₂ =>
    refine .cdrInduction i (t.map σ) ih₁ ?_
    simpa only [List.map_cons, List.map_nil, Term.map_subst, consCase, Term.map,
      show (fun j => (cdrSubstitution i j : Term S _).map σ) = cdrSubstitution i by
        funext j
        by_cases same : j = i <;> simp [cdrSubstitution, same, Term.map]] using ih₂

theorem cdrSubstitution_eval (M : Model S) (env : Fin n → M.primitives.Value) (i : Fin n)
    (t : Term S n) : (t.subst (cdrSubstitution i)).eval M env =
      t.eval M (Function.update env i (M.primitives.cdr (env i))) := by
  rw [Term.eval_subst]
  congr 1
  funext j
  by_cases same : j = i
  · subst j
    simp [cdrSubstitution, Term.eval]
  · simp [cdrSubstitution, same, Term.eval, Function.update_of_ne]

private theorem equal_holds (M : Model S) (env : Fin n → M.primitives.Value) (x y : Term S n) :
    (Term.equal x y).eval M env ≠ M.primitives.nil ↔ x.eval M env = y.eval M env := by
  simp [Term.eval, Primitives.equal, Primitives.ofBool, M.primitives.truth_ne_nil]

private theorem implies_holds (M : Model S) (env : Fin n → M.primitives.Value) (p q : Term S n) :
    (p.implies q).eval M env ≠ M.primitives.nil ↔
      (p.eval M env ≠ M.primitives.nil → q.eval M env ≠ M.primitives.nil) := by
  by_cases h : p.eval M env = M.primitives.nil <;>
    simp [Term.implies, Term.eval, Primitives.ite, h, M.primitives.truth_ne_nil]

theorem sound (h : Proof Γ locals t) (M : Model S) (laws : Laws M.primitives)
    (hΓ : ∀ p ∈ Γ, p.Holds M) (env : Fin n → M.primitives.Value)
    (hLocals : ∀ p ∈ locals, p.eval M env ≠ M.primitives.nil) :
    t.eval M env ≠ M.primitives.nil := by
  induction h with
  | global hp => exact hΓ _ hp env
  | specialize s _ ih =>
    rw [Term.eval_subst]
    exact ih _ (by simp)
  | localHyp hp => exact hLocals _ hp
  | weak Λ h _ ih => exact h.sound M (fun q hq ρ => ih q hq ρ (by simp)) env
  | symm _ ih => exact (equal_holds ..).2 ((equal_holds ..).1 (ih env hLocals)).symm
  | trans _ _ ih₁ ih₂ =>
    exact (equal_holds ..).2 (((equal_holds ..).1 (ih₁ env hLocals)).trans
      ((equal_holds ..).1 (ih₂ env hLocals)))
  | congr body lhs rhs _ ih =>
    apply (equal_holds ..).2
    simp only [Term.eval_subst]
    exact congrArg (body.eval M) (funext fun i => (equal_holds ..).1 (ih i env hLocals))
  | eqMp _ _ ih₁ ih₂ => exact (equal_holds ..).1 (ih₁ env hLocals) ▸ ih₂ env hLocals
  | mp _ _ ih₁ ih₂ => exact (implies_holds ..).1 (ih₁ env hLocals) (ih₂ env hLocals)
  | impliesIntro _ ih =>
    apply (implies_holds ..).2
    intro hp
    exact ih env fun r h => (List.mem_cons.1 h).elim (fun e => e ▸ hp) (hLocals r)
  | carCdrElim _ ih =>
    have ht := (equal_holds ..).1 (ih env hLocals)
    have hc := by
      simpa [Term.eval, Primitives.ofBool, Ne.symm M.primitives.truth_ne_nil] using ht
    exact (equal_holds ..).2 (laws.reconstruct _ hc)
  | cdrInduction i t _ _ base step =>
    refine (InvImage.wf (fun g : Fin _ → M.primitives.Value => g i) laws.wellFounded).induction
      (C := fun g => t.eval M g ≠ M.primitives.nil) env ?_
    intro current ih
    cases hc : M.primitives.consp (current i) with
    | false =>
      apply base current
      intro p hp
      have e := List.mem_singleton.1 hp
      subst p
      exact (equal_holds ..).2 (by simp [Term.eval, Primitives.ofBool, hc])
    | true =>
      apply step current
      intro p hp
      rcases List.mem_cons.1 hp with rfl | h
      · exact (equal_holds ..).2 (by simp [Term.eval, Primitives.ofBool, hc])
      · have e := List.mem_singleton.1 h
        subst p
        rw [cdrSubstitution_eval]
        exact ih _ ⟨hc, Function.update_self i _ _⟩

private theorem addChecked {W : Silmaril.Logic.ACL2.World} (h : Structural.World.Checked W) {name : Name}
    (fresh : W.Fresh name) (p : Sentence W.signature) (proof : Structural.World.Provable W p) :
    Structural.World.Checked (Structural.World.addTheorem W name fresh p proof) := by
  rintro q ⟨entry, found⟩
  change (if entry = name then some p else W.theoremAt entry) = some q at found
  by_cases same : entry = name
  · have hpq : p = q := Option.some.inj ((ite_eq_left same).symm.trans found)
    subst q
    exact bind proof fun r hr => hr.elim Proof.global (h r)
  · exact h q ⟨entry, (ite_eq_right same).symm.trans found⟩

theorem bookChecked {W V : Silmaril.Logic.ACL2.World} (b : Structural.Book W V)
    (hW : Structural.World.Checked W) : Structural.World.Checked V := by
  induction b with
  | nil => exact hW
  | defthm fresh p proof _ ih => exact ih (addChecked hW fresh p proof)

end Silmaril.Proofs.Logic.ACL2.Structural
