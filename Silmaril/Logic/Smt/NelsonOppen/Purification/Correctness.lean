module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Semantics

public section

namespace Silmaril.Logic.Smt.NelsonOppen.Purification

open Silmaril.Logic.Institution.Examples Program

set_option allowUnsafeReducibility true in
attribute [local reducible] Language.toFOL Language.sum Language.inl Language.inr
  FOL.Structure.reduct EQ.Algebra.reduct Fin.cons

variable {S : Type} {L R : Language S} {k m n : Nat}
variable {Γ : Fin k → S} {Δ : Fin m → S}

private def Computes {α : Family S} (M : FOL.Structure (L.sum R).toFOL)
    (p : Program L R α Γ) (ρ : Assignment M Γ)
    (value : ∀ {m} {Δ : Fin m → S}, Assignment M Δ → α m Δ → Prop) : Prop :=
  ∃ (m : Nat) (Δ : Fin m → S) (e : ScopeExtension Γ Δ) (τ : Assignment M Δ) (a : α m Δ),
    e.restrict τ = ρ ∧ value τ a ∧ ∀ post, Runs M p ρ post ↔ post e τ a

private theorem computes_flattenArgs (M : FOL.Structure (L.sum R).toFOL) {w : Fin n → S}
    (work : ∀ (j : Fin n) {m} {Δ : Fin m → S},
      ScopeExtension Γ Δ → Program L R (fun _ Ξ => Var Ξ (w j)) Δ)
    (ρ : Assignment M Γ) (values : ∀ j : Fin n, M.carrier (w j))
    (hw : ∀ (j : Fin n) {m} {Δ : Fin m → S} (e : ScopeExtension Γ Δ) (τ : Assignment M Δ),
      e.restrict τ = ρ → Computes M (work j e) τ (fun υ v => v.eval υ = values j)) :
    Computes M (flattenArgs work) ρ (fun τ vs => ∀ j, (vs j).eval τ = values j) := by
  induction n generalizing k with
  | zero =>
    refine ⟨_, _, .refl, ρ, (fun j => j.elim0), rfl, (fun j => j.elim0), fun _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨_, _, e, τ, head, he, hv, hrun⟩ := hw 0 .refl ρ rfl
    have htail (j : Fin n) {q : Nat} {Ξ : Fin q → S} (d : ScopeExtension _ Ξ)
        (υ : Assignment M Ξ) (hd : d.restrict υ = τ) :
        Computes M (work j.succ (ScopeExtension.trans e d)) υ
          (fun ζ v => v.eval ζ = values j.succ) :=
      hw j.succ (ScopeExtension.trans e d) υ (by rw [ScopeExtension.restrict_trans, hd, he])
    obtain ⟨_, _, d, υ, tail, hd, ht, htailRun⟩ :=
      ih (fun j => fun d => work j.succ (ScopeExtension.trans e d)) τ
        (fun j => values j.succ) htail
    refine ⟨_, _, ScopeExtension.trans e d, υ, Fin.cons (head.rename d) tail,
      by rw [ScopeExtension.restrict_trans, hd, he], ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_zero, Var.eval_rename, hd] using hv
      · simpa only [Fin.cons_succ] using ht j
    · intro post
      simp only [flattenArgs, runs_bind, hrun, htailRun, Runs, ScopeExtension.trans]

private theorem computes_flattenTerm (M : FOL.Structure (L.sum R).toFOL)
    {s : S} (t : EQ.Term (L.sum R).toFOL.toSignature Γ s)
    (e : ScopeExtension Γ Δ) (ρ : Assignment M Δ) :
    Computes M (flattenTerm t e) ρ (fun τ v => v.eval τ = t.eval M.toAlgebra (e.restrict ρ)) := by
  refine EQ.Term.rec (Sg := (L.sum R).toFOL.toSignature) (Γ := Γ)
    (motive := fun s t => ∀ {m} {Δ : Fin m → S} (e : ScopeExtension Γ Δ) (ρ : Assignment M Δ),
      Computes M (flattenTerm t e) ρ (fun τ (v : Var _ s) =>
        v.eval τ = t.eval M.toAlgebra (e.restrict ρ))) ?_ ?_ t e ρ
  · intro i _ _ e ρ
    refine ⟨_, _, .refl, ρ, Var.rename ⟨i, rfl⟩ e, rfl, ?_, fun _ => Iff.rfl⟩
    exact Var.eval_rename ⟨i, rfl⟩ e ρ
  · intro n w s op args ih m Δ e ρ
    have hargs := computes_flattenArgs M
      (fun j => fun d => flattenTerm (args j) (ScopeExtension.trans e d))
      ρ (fun j => (args j).eval M.toAlgebra (e.restrict ρ)) (by
        intro j _ _ d τ hd
        simpa only [ScopeExtension.restrict_trans, hd] using ih j (ScopeExtension.trans e d) τ)
    obtain ⟨_, _, d, τ, vs, hd, hv, hrun⟩ := hargs
    let x := M.op op (fun j => (vs j).eval τ)
    refine ⟨_, _, .push d _, Fin.cons x τ, ⟨0, rfl⟩, hd, ?_, ?_⟩
    · exact congrArg (M.op op) (funext hv)
    · intro post
      simp only [flattenTerm, runs_bind, hrun, Runs, ScopeExtension.trans, x]

private theorem runs_flattenLiteral (M : FOL.Structure (L.sum R).toFOL)
    (lit : Literal (L.sum R) Γ) (e : ScopeExtension Γ Δ) (ρ : Assignment M Δ)
    (post : Post M Δ UnitFamily) (q : Prop)
    (hpost : ∀ {m} {Ξ : Fin m → S} (d : ScopeExtension Δ Ξ) (τ : Assignment M Ξ),
      d.restrict τ = ρ → (post d τ () ↔ q)) :
    Runs M (flattenLiteral lit e) ρ post ↔ lit.toFormula.Holds M (e.restrict ρ) ∧ q := by
  obtain ⟨pos, atom⟩ := lit
  change _ ↔ (signed pos atom.toFormula).Holds M (e.restrict ρ) ∧ q
  cases atom with
  | eq lhs rhs =>
    obtain ⟨_, _, d, τ, vl, hd, hl, hleft⟩ := computes_flattenTerm M lhs e ρ
    obtain ⟨_, _, f, υ, vr, hf, hr, hright⟩ :=
      computes_flattenTerm M rhs (ScopeExtension.trans e d) τ
    have ht : (ScopeExtension.trans d f).restrict υ = ρ := by
      rw [ScopeExtension.restrict_trans, hf, hd]
    simp only [flattenLiteral, runs_bind, hleft, hright, Runs, ScopeExtension.trans,
      Assertion.Holds, Var.eval_rename, hf, hl, ScopeExtension.restrict_trans, hd, hr,
      holds_signed, Atom.toFormula, FOL.Formula.Holds, hpost _ _ ht]
  | rel r args =>
    have hargs := computes_flattenArgs M
      (fun j => fun d => flattenTerm (args j) (ScopeExtension.trans e d))
      ρ (fun j => (args j).eval M.toAlgebra (e.restrict ρ)) (by
        intro j _ _ d τ hd
        simpa only [ScopeExtension.restrict_trans, hd] using
          computes_flattenTerm M (args j) (ScopeExtension.trans e d) τ)
    obtain ⟨_, _, d, τ, vs, hd, hv, hrun⟩ := hargs
    cases r <;>
      simp only [flattenLiteral, runs_bind, hrun, Runs, ScopeExtension.trans,
        Assertion.Holds, holds_signed, Atom.toFormula, FOL.Formula.Holds, hpost _ _ hd] <;>
      rw [show (fun j => (vs j).eval τ) =
        (fun j => (args j).eval M.toAlgebra (e.restrict ρ)) from funext hv]

theorem runs_flatten (M : FOL.Structure (L.sum R).toFOL)
    (input : List (Literal (L.sum R) Γ)) (e : ScopeExtension Γ Δ) (ρ : Assignment M Δ) :
    Runs M (flatten input e) ρ (fun _ _ _ => True) ↔ LiteralsHold M input (e.restrict ρ) := by
  induction input generalizing m with
  | nil => simp [flatten, Runs, LiteralsHold, HoldsList]
  | cons lit rest ih =>
    rw [flatten, runs_bind, runs_flattenLiteral M _ _ _ _ (LiteralsHold M rest (e.restrict ρ))]
    · simp only [LiteralsHold, List.map_cons, HoldsList, List.mem_cons, forall_eq_or_imp]
    · intro _ _ d τ hd
      simpa only [ScopeExtension.restrict_trans, hd] using ih (ScopeExtension.trans e d) τ

theorem holds_iff (M : FOL.Structure (L.sum R).toFOL)
    (input : List (Literal (L.sum R) Γ)) (ρ : Assignment M Γ) :
    LiteralsHold M input ρ ↔
      ∃ τ, (purify input).extension.restrict τ = ρ ∧ (purify input).Holds M τ := by
  simpa only [purify, NelsonOppen.ScopeExtension.restrict, and_true] using
    (runs_flatten M input .refl ρ).symm.trans (runs_iff_exists _ M ρ (fun _ _ => True))

end Silmaril.Logic.Smt.NelsonOppen.Purification
