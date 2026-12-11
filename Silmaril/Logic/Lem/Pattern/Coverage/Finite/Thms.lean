module

public import Silmaril.Logic.Lem.Pattern.Coverage.Finite.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Thms
public import Silmaril.Logic.Lem.Pattern.Expression.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Coverage.Finite

/-! # Exact finite coverage and specialization at nested occurrences -/

public section
namespace Silmaril.Logic.Lem.Pattern
namespace Cube

variable {cs : List Cube}

theorem under_iff (path : Path) (c : Cube) (bits : Bits) :
    (under path c).accepts bits ↔ c.accepts (fun p => bits (path ++ p)) :=
  Proofs.under_iff path c bits

/-- Specialization preserves row membership in the union on the indicated cell. -/
theorem specialize_iff {g : Cube} {bits : Bits} (h : g.accepts bits) :
    (∃ d ∈ specialize g cs, d.accepts bits) ↔ ∃ c ∈ cs, c.accepts bits :=
  Proofs.specialize_iff h

/-- The executable fuel always suffices, even with repeated paths,
overlapping rows and inconsistent tests. -/
theorem covers_iff {fuel : Nat} (ok : cs.flatten.length ≤ fuel) :
    covers fuel cs = true ↔ Total cs :=
  ⟨fun h bits => covers_sound bits h, Proofs.complete ok⟩

/-- Decomposition need not start at the first column or follow the
checker's splitting order. No disjointness assumption is needed. -/
theorem total_cases {ι : Type} (gs : ι → Cube) (all : ∀ bits, ∃ i, (gs i).accepts bits) :
    Total cs ↔ ∀ i, Total (specialize (gs i) cs) :=
  Proofs.total_cases gs all

/-- A Boolean or list spine at any product, payload or element path. -/
theorem bit_cases (path : Path) :
    Total cs ↔ ∀ b : Bool, Total (specialize [(path,b)] cs) :=
  total_cases _ fun bits => ⟨bits path, by simp [accepts]⟩

open Datatype.Adapter.Coverage in
/-- The installed tag encoding has no missing cases on arbitrary bits. -/
theorem tag_total (n : Nat) (path : Path) (bits : Bits) :
    ∃ i : Fin (n+1), (under path (guard i)).accepts bits := by
  obtain ⟨i,h⟩ := Proofs.prefix_total n (fun p => bits (path ++ false :: p))
  exact ⟨i, (under_iff ..).mpr ((under_iff ..).mpr h)⟩

open Datatype.Adapter.Coverage in
/-- Apply repeatedly for a finite matrix of nested constructor tests.
Each submatrix retains all constraints from the other columns. -/
theorem constructor_cases (n : Nat) (path : Path) :
    Total cs ↔ ∀ i : Fin (n+1), Total (specialize (under path (guard i)) cs) :=
  total_cases _ (tag_total n path)

end Cube

open Core in
/-- Completeness concerns the finite observation matrix. A custom
primitive without a route can still match in the source semantics. -/
theorem covered_iff {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F}
    {n : Nat} {l : Locals n} {a r : Ty n} (cs : List (Clause M l a r)) :
    covered cs = true ↔ hasCatchAll cs = true ∨ Cube.Total (cs.filterMap fun c => c.pat.cube) := by
  unfold covered
  rw [Bool.or_eq_true_iff, Cube.covers_iff (Nat.le_refl _)]

open Core in
/-- Characterize strict admission of source arms, including all
patterns and bodies, independently of the order of coverage splits. -/
theorem Expression.admitWith_iff {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F}
    {n : Nat} (R : Resolver M n) (l : Locals n) (a r : Ty n)
    (body : Surface.Pattern → Resolver.Body F r) (rows : Expression.Rows) (span : Surface.Span) :
    (Expression.admitWith R l a r body rows span).isOk = true ↔
      TupleArity.Consistent rows.arities ∧ ∃ cs, R.armsWith l a r body rows = .ok cs ∧
        (hasCatchAll cs = true ∨ Cube.Total (cs.filterMap fun c => c.pat.cube)) := by
  simp only [Expression.Proofs.admit_iff, covered_iff]

end Silmaril.Logic.Lem.Pattern
