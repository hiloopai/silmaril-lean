module

public import Silmaril.Machine.PageData.Defs
import Silmaril.Proofs.Machine.PageData.Correlated

/-!
# Page-value set laws

Laws about `proj`, `update`, `Indep` and `indepClosure` for `PageSet`.

## Summary

| Theorem | Statement |
|---------|-----------|
| `proj_mono` | Subset implies projected subset |
| `mem_proj` | Each page of a member is in its projection |
| `proj_univ` | Projection of the full set is the full set |
| `update_at` | An updated sequence returns the new value at the target index |
| `update_ne` | An updated sequence is unchanged at all other indices |
| `update_mem_indepClosure` | Updating with a reachable value stays in the closure |
| `subset_indepClosure` | Every set is contained in its independence closure |
| `proj_indepClosure` | Projections are preserved by the closure operator |
| `indepClosure_idempotent` | The closure is idempotent |
| `indep_iff_eq_indepClosure` | Independence characterised as equality with the closure |
| `correlated_exists` | There exist correlated `PageSet`s (demonstrated concretely) |

The last theorem is the key point: `PageSet` can carry cross-page correlation
that per-page projections cannot.
-/

@[expose] public section

namespace Silmaril.Machine.PageData

variable {n k : Nat}

/-! ### Projection -/

/-- Projection is monotone: a smaller set has smaller per-page projections. -/
theorem proj_mono {s t : PageSet n k} (h : s ⊆ t) (i : Fin k) :
    proj s i ⊆ proj t i :=
  fun _ ⟨seq, hs, heq⟩ => ⟨seq, h hs, heq⟩

/-- Each page of a member sequence lies in the corresponding projection. -/
theorem mem_proj {s : PageSet n k} {seq : PageSeq n k} (hs : seq ∈ s) (i : Fin k) :
    seq i ∈ proj s i :=
  ⟨seq, hs, rfl⟩

/-- Projecting the full set gives the full set of page values. -/
theorem proj_univ (n k : Nat) (i : Fin k) :
    proj (Set.univ : PageSet n k) i = Set.univ := by
  ext v; simp only [proj, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨fun _ => v, trivial, rfl⟩

/-! ### Update -/

/-- An updated sequence returns the new value at the target index. -/
theorem update_at (seq : PageSeq n k) (i : Fin k) (v : PageVal n) :
    update seq i v i = v := by simp [update]

/-- An updated sequence is unchanged at all other indices. -/
theorem update_ne (seq : PageSeq n k) (i : Fin k) (v : PageVal n) {j : Fin k} (hne : j ≠ i) :
    update seq i v j = seq j := by simp [update, hne]

/-- Updating a member sequence at index `i` with any reachable value from
`proj s i` produces a sequence in `indepClosure s`.  Each page retains a
value reachable in `s` at that index: the unmodified pages inherit their
values from `seq ∈ s`, and the new page `i` carries `v ∈ proj s i`.
The result need not lie in `s` itself; independent substitution may violate
the correlated constraints that `s` imposes across pages. -/
theorem update_mem_indepClosure {s : PageSet n k} {seq : PageSeq n k} (hs : seq ∈ s)
    {i : Fin k} {v : PageVal n} (hv : v ∈ proj s i) :
    update seq i v ∈ indepClosure s := by
  intro j; simp only [update]
  split_ifs with h
  · subst h; exact hv
  · exact mem_proj hs j

/-! ### Independence closure -/

/-- Every set is a subset of its independence closure. -/
theorem subset_indepClosure (s : PageSet n k) : s ⊆ indepClosure s :=
  fun seq hs _i => ⟨seq, hs, rfl⟩

/-- Projections are preserved by the independence closure operator. -/
theorem proj_indepClosure (s : PageSet n k) (i : Fin k) :
    proj (indepClosure s) i = proj s i := by
  ext v; constructor
  · rintro ⟨seq, hseq, rfl⟩; exact hseq i
  · rintro ⟨seq, hs, rfl⟩; exact ⟨seq, fun j => ⟨seq, hs, rfl⟩, rfl⟩

/-- The independence closure is idempotent. -/
theorem indepClosure_idempotent (s : PageSet n k) :
    indepClosure (indepClosure s) = indepClosure s := by
  ext seq; constructor
  · intro h i; exact proj_indepClosure s i ▸ h i
  · intro h i; exact (proj_indepClosure s i).symm ▸ h i

/-- A set is independent if and only if it equals its independence closure. -/
theorem indep_iff_eq_indepClosure {s : PageSet n k} :
    Indep s ↔ s = indepClosure s := by
  constructor
  · intro h; ext seq; exact ⟨fun hs i => mem_proj hs i, h seq⟩
  · intro h seq hall; rw [h]; exact hall

/-! ### Correlation -/

/-- There exist correlated `PageSet`s: the "equal pages" set over two
single-byte pages has trivial per-page projections (both `Set.univ`) yet
excludes sequences with differing pages.  Hence `PageSet` captures strictly
more than the product of its per-page projections. -/
theorem correlated_exists : ∃ s : PageSet 1 2, ¬ Indep s :=
  ⟨{seq | seq 0 = seq 1}, Proofs.Machine.PageData.correlated_exists⟩

end Silmaril.Machine.PageData
