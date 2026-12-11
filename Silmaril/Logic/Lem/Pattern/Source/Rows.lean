module

public import Silmaril.Logic.Lem.Pattern.Source.Lowering
public import Silmaril.Logic.Lem.Pattern.Occurrence.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows

/-! # Priority with open source bodies -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} {rows : Pattern.Expression.Rows} (A : Arms R l a rows)
  {δ : TyEnv ps.length} {ρ : Env δ l.ctx} {x : Val δ a}

/-- Children retain even unused binders and locals shadowed by the pattern. -/
theorem Arms.locals (i : Fin rows.length) :
    (A.sites r i).locals = Pattern.Expression.namesWith (R.bindsName l) (rows.get i).1 ++ l.map Prod.fst := by
  change ((A.pat i).scope l).map _ = _
  rw [Pat.scope_eq, List.map_append, R.resolve_names (A.resolved i)]

theorem Arms.hit_iff : A.Hits δ ρ x ↔ ∃ i σ, A.Priority δ ρ x i σ :=
  ⟨Proofs.priority A, fun ⟨i,σ,h⟩ => ⟨i,σ,h.1⟩⟩

theorem Arms.unique {i j : Fin rows.length} {σ τ}
    (h : A.Priority δ ρ x i σ) (k : A.Priority δ ρ x j τ) : i = j ∧ HEq σ τ :=
  Proofs.unique A h k

/-- Every open interpretation of the selected original RHS is called
in its matching environment, independently of the completion. -/
theorem Arms.select_eq {i σ} (h : A.Priority δ ρ x i σ)
    (rhs : ∀ j, (A.sites r j).Value δ) (miss : Val δ r) :
    A.select δ rhs ρ x miss = rhs i (toScope (scope _).property δ σ) :=
  Proofs.select_eq A h rhs miss

theorem Arms.select_miss (h : ¬ A.Hits δ ρ x)
    (rhs : ∀ j, (A.sites r j).Value δ) (miss : Val δ r) :
    A.select δ rhs ρ x miss = miss := by
  rw [Arms.select, dite_eq_right (mt A.hit_iff.mpr h)]

theorem Arms.binds {i σ} (h : A.Priority δ ρ x i σ) :
    (A.pat i).Binds δ x l ρ σ ∧ (A.pat i).occurrences.map BindingAt.name =
      Pattern.Expression.namesWith (R.bindsName l) (rows.get i).1 :=
  ⟨(A.pat i).matches_binds h.1, R.occurrence_names (A.resolved i)⟩

variable (bs : ∀ i, (A.sites r i).Code F)

/-- Exhaustiveness is independent of every supplied body term. -/
theorem Arms.exhaustive_iff : A.Exhaustive ↔ Covers (A.clauses bs) := by
  unfold Arms.Exhaustive Covers
  simp only [first_exists_iff, ← Proofs.hits A bs]

theorem Arms.of_covered (ok : covered (A.clauses bs) = true) : A.Exhaustive :=
  (A.exhaustive_iff bs).mpr (covered_sound ok)

theorem Arms.first {k : Nat} {y : Val δ r} (h : First δ ρ x (A.clauses bs) k y) :
    ∃ i σ, i.val = k ∧ A.Priority δ ρ x i σ ∧ (bs i).eval M δ (toScope (scope _).property δ σ) = y :=
  Proofs.first A bs h

end Silmaril.Logic.Lem.Pattern.Source
