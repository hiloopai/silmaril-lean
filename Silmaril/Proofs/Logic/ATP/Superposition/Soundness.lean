module

public import Silmaril.Logic.ATP.Superposition.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.ATP.Superposition

open Silmaril.Consequence Silmaril.Logic.Institution.Examples
open Silmaril.Logic.ATP.Superposition
open Silmaril.Logic.Egg.Core

variable {S : FOL.Signature} {k : Nat} {Γ : Fin k → S.S}

private theorem holds_disj (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i))
    (p q : FOL.Formula S Γ) : (disj p q).Holds M a ↔ p.Holds M a ∨ q.Holds M a := by
  change (¬ (¬ p.Holds M a ∧ ¬ q.Holds M a)) ↔ _
  by_cases hp : p.Holds M a <;> simp [hp]

private theorem satAt_append (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i))
    (c d : Clause S Γ) : Clause.SatAt M a (c ++ d) ↔ c.SatAt M a ∨ d.SatAt M a := by
  simp only [Clause.SatAt, Gentzen.Clausal.ClauseSat, List.mem_append]
  constructor
  · rintro ⟨l, hc | hd, hl⟩
    · exact Or.inl ⟨l, hc, hl⟩
    · exact Or.inr ⟨l, hd, hl⟩
  · rintro (⟨l, hc, hl⟩ | ⟨l, hd, hl⟩)
    · exact ⟨l, Or.inl hc, hl⟩
    · exact ⟨l, Or.inr hd, hl⟩

private theorem satAt_singleton (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i))
    (l : Literal S Γ) : Clause.SatAt M a [l] ↔ (literalFormula l).Holds M a := by
  cases l <;> simp [Clause.SatAt, Gentzen.Clausal.ClauseSat, Gentzen.signedSat,
    literalFormula, Atom.Holds, FOL.Formula.Holds]

theorem decode_holds (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i))
    (p : FOL.Formula S Γ) {c : Clause S Γ} (h : decode p = some c) :
    p.Holds M a ↔ c.SatAt M a := by
  induction p using decode.induct with
  | case6 _ p q hp hq =>
      change ((decode p).bind fun c => (decode q).map (c ++ ·)) = some c at h
      cases e₁ : decode p with
      | none => simp [e₁] at h
      | some left =>
        cases e₂ : decode q with
        | none => simp [e₁, e₂] at h
        | some right =>
          simp only [e₁, e₂, Option.bind_some, Option.map_some, Option.some.injEq] at h
          subst c
          rw [show FOL.Formula.not (.and (.not p) (.not q)) = disj p q from rfl,
            holds_disj, hp a e₁, hq a e₂, satAt_append]
  | case7 => simp only [decode, reduceCtorEq] at h
  | _ =>
      simp only [decode, Option.some.injEq] at h
      subst c
      simp [Clause.SatAt, Gentzen.Clausal.ClauseSat, Gentzen.signedSat, Atom.Holds,
        Atom.toFormula, FOL.Formula.Holds]

theorem decode_toMatrix (c : Clause S Γ) : decode c.toMatrix = some c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      have h : decode (literalFormula l) = some [l] := by
        cases l <;> rename_i atom <;> cases atom <;> rfl
      simp [Clause.toMatrix, disj, decode, h, ih]

theorem holds_universalClosure (M : FOL.Structure S) (p : FOL.Formula S Γ) :
    (universalClosure p).Holds M ↔ ∀ a : ∀ i, M.carrier (Γ i), p.Holds M a := by
  induction k with
  | zero =>
      refine ⟨fun h a => ?_, fun h => h _⟩
      have e : a = fun i => i.elim0 := funext fun i => i.elim0
      rw [e]
      exact h
  | succ k ih =>
      rw [universalClosure, ih]
      change (∀ a : ∀ i, M.carrier ((Γ ∘ Fin.succ) i),
        ∀ b : ∀ i, M.carrier (Γ i), (∀ i, HEq (b i.succ) (a i)) → p.Holds M b) ↔ _
      exact ⟨fun h b => h (fun i => b i.succ) b (fun _ => HEq.rfl), fun h _ b _ => h b⟩

theorem locallySound (gt : ∀ {s}, GroundTerm S s → GroundTerm S s → Prop) :
    (calculus gt).LocallySound ClosedClause.Holds := by
  intro M r ps c step h
  cases step with
  | intoDisequality op i args lhs rhs other σ _ _ =>
      intro a
      change (∀ j : Fin 0, M.carrier ((Fin.elim0 : Fin 0 → S.S) j)) at a
      have hEq := (satAt_singleton M _ (.pos (.eq lhs rhs))).mp
        (h ⟨_, _, [.pos (.eq lhs rhs)]⟩ List.mem_cons_self (fun j => (σ j).eval M.toAlgebra a))
      change lhs.eval M.toAlgebra _ = rhs.eval M.toAlgebra _ at hEq
      rw [← Pattern.eval_instantiate σ M.toAlgebra a lhs,
        ← Pattern.eval_instantiate σ M.toAlgebra a rhs] at hEq
      have hCong : (EQ.Term.app op (Function.update args i (Pattern.instantiate σ lhs))).eval
          M.toAlgebra a =
          (EQ.Term.app op (Function.update args i (Pattern.instantiate σ rhs))).eval
            M.toAlgebra a := by
        simp only [EQ.Term.eval]
        apply congrArg (M.op op)
        funext j
        by_cases e : j = i
        · subst j
          simpa only [Function.update_self] using hEq
        · simp [Function.update_of_ne e]
      apply (satAt_singleton M a _).mpr
      have hNe := (satAt_singleton M a _).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self) a)
      change ¬ _ = other.eval M.toAlgebra a at hNe ⊢
      rwa [hCong] at hNe
  | equalityResolution t =>
      have hUnit : Clause.SatAt M (fun j => j.elim0) [.neg (.eq t t)] :=
        h (ground [.neg (.eq t t)]) List.mem_cons_self (fun j => j.elim0)
      have hNe := (satAt_singleton M _ (.neg (.eq t t))).mp hUnit
      exact False.elim (hNe rfl)

end Silmaril.Proofs.Logic.ATP.Superposition
