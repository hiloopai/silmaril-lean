module

public import Silmaril.Machine.PageData.Defs

/-!
# Correlation: a concrete correlated `PageSet`

The diagonal set `{seq | seq 0 = seq 1}` over `PageSeq 1 2` is not independent:
it rules out sequences where the two pages differ, even though each page's
projection equals `Set.univ` (every value is reachable independently).  This
witnesses that `PageSet` can capture cross-page correlation that per-page
projection discards.
-/

public section

namespace Silmaril.Proofs.Machine.PageData

open Silmaril.Machine.PageData

/-- The "equal pages" set over two single-byte pages is not independent.
Its per-page projections are both `Set.univ`, yet sequences with differing
pages are excluded, so the whole-collection description carries strictly more
information than the product of its projections. -/
theorem correlated_exists :
    ¬ Indep ({seq : PageSeq 1 2 | seq 0 = seq 1} : PageSet 1 2) := by
  intro hind
  -- Any page value `v` appears at any page index in the diagonal set:
  -- take the constant sequence `fun _ => v` with both pages equal to `v`.
  have hfull : ∀ (i : Fin 2) (v : PageVal 1),
      v ∈ proj ({seq : PageSeq 1 2 | seq 0 = seq 1} : PageSet 1 2) i :=
    fun i v => ⟨fun _ => v, rfl, rfl⟩
  -- Establish that `const 0 ≠ const 1` as page values.
  have hne : (fun _ : Fin 1 => (0 : UInt8)) ≠ fun _ => 1 :=
    fun h => absurd (congr_fun h ⟨0, by omega⟩) (by decide)
  -- Applying `Indep` forces the `(const 0, const 1)` sequence into the diagonal.
  have hmem :=
    hind (fun (i : Fin 2) => if i = 0 then (fun _ : Fin 1 => (0 : UInt8)) else fun _ => 1)
      fun i => hfull i _
  -- Reduce the conditional: page 0 gets `const 0`, page 1 gets `const 1`.
  simp only [Set.mem_ofPred_eq,
    show ((1 : Fin 2) = 0) = False from eq_false (by decide),
    ite_true, ite_false] at hmem
  exact hne hmem

end Silmaril.Proofs.Machine.PageData
