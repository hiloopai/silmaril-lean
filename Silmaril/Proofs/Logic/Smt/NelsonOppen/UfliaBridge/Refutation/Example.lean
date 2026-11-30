module

import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Background
import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Thms
meta import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Thms

/-! Checked refutation of the typed assertion `f (0 + 0) < f 0`. -/

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample

open Silmaril.Logic.Institution.Examples

private inductive Op : (n : Nat) → (Fin n → Uflia.SortCode Unit) → Uflia.SortCode Unit → Type
  | f : Op 1 (fun _ => .int) .int

private abbrev signature : Uflia.Signature Unit := ⟨Op⟩
private abbrev left := ufLanguage signature
private abbrev right := builtinLanguage Unit

private def problem : Uflia.Problem signature :=
  let zero := Uflia.Term.integer (A := signature) 0
  let f (t : Uflia.Term signature .int) : Uflia.Term signature .int :=
    .app (.uf Op.f) (fun _ => t)
  let sum : Uflia.Term signature .int := .app .add (fun _ => zero)
  [.app .lt (Fin.cons (f sum) (fun _ => f zero))]

-- The right theory uses x + 0 = x and the fact that x < x never returns true.
private def ltIrreflSentence : FOL.Sentence right.toFOL :=
  let x : EQ.Term right.toFOL.toSignature (fun _ : Fin 1 => .int) .int := .var 0
  let cmp : EQ.Term right.toFOL.toSignature (fun _ : Fin 1 => .int) .bool :=
    .app Uflia.Operation.lt (fun _ => x)
  let tt : EQ.Term right.toFOL.toSignature (fun _ : Fin 1 => .int) .bool :=
    .app (n := 0) (w := Fin.elim0) (.boolean true) (fun i => i.elim0)
  ⟨Fin.elim0, .all (funext fun i => i.elim0) (.not (.eq cmp tt))⟩

private abbrev theory : Set (FOL.Sentence right.toFOL) := {addZeroSentence Unit, ltIrreflSentence}

private theorem valid : ValidBuiltinTheory theory := by
  intro C φ hφ
  change φ = addZeroSentence Unit ∨ φ = ltIrreflSentence at hφ
  rcases hφ with rfl | rfl
  · exact holds_addZeroSentence C
  · intro ρ _ h
    let x : Int := ρ 0
    change decide (x < x) = true at h
    exact Int.lt_irrefl x (of_decide_eq_true h)

private abbrev pure := purifyProblem (mixedInput problem)

-- Purification emits a fresh variable per application occurrence in reverse index order.
private abbrev truth : Fiber pure.scope .bool := ⟨⟨0, by decide⟩, rfl⟩
private abbrev cmp : Fiber pure.scope .bool := ⟨⟨1, by decide⟩, rfl⟩
private abbrev fZero : Fiber pure.scope .int := ⟨⟨2, by decide⟩, rfl⟩
private abbrev argZero : Fiber pure.scope .int := ⟨⟨3, by decide⟩, rfl⟩
private abbrev fSum : Fiber pure.scope .int := ⟨⟨4, by decide⟩, rfl⟩
private abbrev argSum : Fiber pure.scope .int := ⟨⟨5, by decide⟩, rfl⟩

private theorem binary_args {D : Type} (args : Fin 2 → D) :
    args = Fin.cons (args 0) (fun _ => args 1) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rw [Subsingleton.elim j 0]
  rfl

private theorem left_constraints (a : Arrangement pure.scope)
    (sat : SideSat ∅ _ (a.augment pure.problem.1))
    (sameArgs : a.equal argSum argZero = true) :
    a.equal fSum fZero = true ∧ a.equal cmp truth = true := by
  obtain ⟨M, ρ, _, h⟩ := sat
  let _ : DecidableEq left.toFOL.S := inferInstanceAs (DecidableEq (Uflia.SortCode Unit))
  have ha : a.Realizes ρ := (Arrangement.holds_formula_iff (Sg := left.toFOL) a).1
    (h _ List.mem_cons_self)
  have hArg : ρ argSum.val = ρ argZero.val := (ha _ argSum argZero).1 sameArgs
  have specialize (v x : M.carrier .int) (args : Fin 1 → M.carrier .int)
      (hDef : v = M.op Op.f args) (hArg : args 0 = x) : v = M.op Op.f (fun _ => x) :=
    hDef.trans (congrArg (M.op Op.f) (funext fun i => Subsingleton.elim i 0 ▸ hArg))
  have get (i : Fin 4) := h _ (List.getElem_mem (l := a.augment pure.problem.1) i.isLt)
  have hSum := specialize (ρ fSum.val) (ρ argSum.val) _ (get 1) rfl
  have hZero := specialize (ρ fZero.val) (ρ argZero.val) _ (get 2) rfl
  exact ⟨(ha _ fSum fZero).2 (hSum.trans (hArg ▸ hZero.symm)), (ha _ cmp truth).2 (get 3)⟩

private theorem right_constraints (a : Arrangement pure.scope)
    (sat : SideSat theory _ (a.augment pure.problem.2)) :
    a.equal argSum argZero = true ∧ ¬ (a.equal fSum fZero = true ∧ a.equal cmp truth = true) := by
  obtain ⟨M, ρ, hT, h⟩ := sat
  let _ : DecidableEq right.toFOL.S := inferInstanceAs (DecidableEq (Uflia.SortCode Unit))
  have ha : a.Realizes ρ := (Arrangement.holds_formula_iff (Sg := right.toFOL) a).1
    (h _ List.mem_cons_self)
  have hAdd : (addZeroSentence Unit).Holds M := hT _ (Or.inl rfl)
  have hLt : ltIrreflSentence.Holds M := hT _ (Or.inr rfl)
  have get (i : Fin 7) := h _ (List.getElem_mem (l := a.augment pure.problem.2) i.isLt)
  have nullary {s : Uflia.SortCode Unit} (op : right.Op 0 Fin.elim0 s)
      (args : ∀ i : Fin 0, M.carrier (i.elim0 : Uflia.SortCode Unit)) :
      M.op op args = M.op op (fun i => i.elim0) :=
    congrArg (M.op op) (funext fun i => i.elim0)
  let zero := M.op (.integer 0) (fun i => i.elim0)
  have zeroDef (v : M.carrier .int) (args : ∀ i : Fin 0, M.carrier (i.elim0 : Uflia.SortCode Unit))
      (hv : v = M.op (.integer 0) args) : v = zero :=
    hv.trans (nullary (.integer 0) args)
  have addZero (x : M.carrier .int) : M.op .add (Fin.cons x (fun _ => zero)) = x := by
    have normalize (args : Fin 2 → M.carrier .int) (h : M.op .add args = x)
        (hx : args 0 = x) (hy : args 1 = zero) : M.op .add (Fin.cons x (fun _ => zero)) = x := by
      rwa [binary_args args, hx, hy] at h
    exact normalize _ (hAdd (fun _ => x) (fun i => i.elim0)) rfl (nullary (.integer 0) _)
  constructor
  · have specialize (args : Fin 2 → M.carrier .int)
        (hDef : ρ argSum.val = M.op .add args)
        (hx : args 0 = zero) (hy : args 1 = zero) : ρ argSum.val = ρ argZero.val := by
      have hz := zeroDef (ρ argZero.val) _ (get 4)
      rw [binary_args args, hy] at hDef
      exact hDef.trans ((addZero (args 0)).trans (hx.trans hz.symm))
    exact (ha _ argSum argZero).2 (specialize _ (get 3) (zeroDef _ _ (get 1)) (zeroDef _ _ (get 2)))
  · rintro ⟨sameResults, isTrue⟩
    have specialize (args : Fin 2 → M.carrier .int)
        (hDef : ρ cmp.val = M.op .lt args)
        (hx : args 0 = ρ fSum.val) (hy : args 1 = ρ fZero.val) : False := by
      have hRes : ρ fSum.val = ρ fZero.val := (ha _ fSum fZero).1 sameResults
      have hBool : ρ cmp.val = ρ truth.val := (ha _ cmp truth).1 isTrue
      have truthDef (args : ∀ i : Fin 0, M.carrier (i.elim0 : Uflia.SortCode Unit))
          (ht : ρ truth.val = M.op (.boolean true) args) :
          ρ truth.val = M.op (.boolean true) (fun i => i.elim0) :=
        ht.trans (nullary (.boolean true) args)
      have same : args = fun _ => ρ fZero.val := by
        rw [binary_args args, hx, hy, hRes]
        exact (binary_args (fun _ => ρ fZero.val)).symm
      rw [same] at hDef
      exact hLt (fun _ => ρ fZero.val) (fun i => i.elim0)
        (hDef.symm.trans (hBool.trans ((truthDef _ (get 6)).trans (nullary (.boolean true) _).symm)))
    exact specialize _ (get 5) rfl rfl

private def proofChecker {P : Type} {judgment : P → Prop} :
    SoundChecker judgment (fun p => PLift (judgment p)) where
  check _ _ := true
  sound {_ e} _ := e.down

private abbrev ProofEvidence := Evidence (A := signature)
  (fun Δ Φ => PLift (¬ SideSat ∅ Δ Φ)) (fun Δ Ψ => PLift (¬ SideSat theory Δ Ψ))

private def evidence : ProofEvidence problem :=
  fun a =>
    if hArg : a.equal argSum argZero = true then
      if hOut : a.equal fSum fZero = true ∧ a.equal cmp truth = true then
        some (.inr ⟨fun sat => (right_constraints a sat).2 hOut⟩)
      else
        some (.inl ⟨fun sat => hOut (left_constraints a sat hArg)⟩)
    else
      some (.inr ⟨fun sat => hArg (right_constraints a sat).1⟩)

private def checker := refutationChecker (A := signature) valid (fun _ => proofChecker) (fun _ => proofChecker)

private theorem check_pure {n : Nat} {Δ : Fin n → Uflia.SortCode Unit}
    (p : PureProblem left right Δ)
    (e : RefutationEvidence (fun Φ => PLift (¬ SideSat ∅ Δ Φ))
      (fun Ψ => PLift (¬ SideSat theory Δ Ψ)) p)
    (ok : ∀ a, checkComponent proofChecker proofChecker (arrange a p) (e a) = true) :
    (NelsonOppen.refutationChecker proofChecker proofChecker).check p e = true :=
  decide_eq_true fun a _ => ok a

private theorem check_of_components (p : Uflia.Problem signature) (e : ProofEvidence p)
    (ok : ∀ a : Arrangement (purify (mixedInput p)).scope,
      checkComponent proofChecker proofChecker (arrange a (purifyProblem (mixedInput p)).problem)
        (e a) = true) : checker.check p e = true := by
  have h := check_pure (Δ := (purify (mixedInput p)).scope) (purifyProblem (mixedInput p)).problem e ok
  simp only [checker, UfliaBridge.refutationChecker, mixedRefutationChecker]
  exact h

/-- Prove acceptance per arrangement without evaluating the exhaustive matrix enumeration. -/
private theorem accepted : checker.check problem evidence = true := by
  refine check_of_components problem evidence ?_
  intro a
  unfold evidence
  split
  · split <;> rfl
  · rfl

example : problem.Unsat := checker.sound accepted

-- The empty scope still has one arrangement, and a missing certificate is rejected.
#guard (checker.certify [] (fun _ => none)).isNone

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample
