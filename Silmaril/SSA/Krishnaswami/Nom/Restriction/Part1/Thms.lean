module

public import Silmaril.SSA.Krishnaswami.Nom.Support.Thms
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Embedding.Basic
import Silmaril.Proofs.SSA.Krishnaswami.Nom.Restriction.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Restriction of names (heap-monad.md §3; lab-assertions-theory.md 0.1, 2.1)

For a nominal set `X`, `Res 𝔸 X` is the set `N X` of elements `νB. x`: an `x` with the names of
the finite set `B` made private.

* `ResRel`: two representatives `(B, x)` and `(B', x')` are equivalent when some permutation
  takes `x` to `x'`, fixes the names of `supp x` outside `B`, and takes the names of `supp x`
  in `B` to names of `B'` and the others to names outside `B'`.  The set `B` need not be
  contained in `supp x`: only `B ∩ supp x` matters, so `νB. x` is `ν(B ∩ supp x). x`, as in
  `heap-monad.md` 3.1.
* `Res.mk B x` is `νB. x`.
* The permutations act by `π • νB. x = ν(π B). (π • x)`, and `supp x ∖ B` supports `νB. x`
  (`Res.supports_mk`).  So `Res 𝔸 X` is a nominal set.

* `Res.nu C`: the map `νC : N X → N X`, with `νC. (νB. x) = ν(C ∪ B). x`
  (`lab-assertions-theory.md` 2.1 (a)).
* `exists_fresh_perm`: a finite set of names can be moved, by a permutation that fixes a given
  finite set disjoint from it, to names outside any finite set.
* `Res.supp_mk`: `supp (νB. x) = supp x ∖ B` (`heap-monad.md` 3.2 (b)).
* `Res.exists_rep_disjoint`: every element has a representative whose private names avoid a
  given finite set (`heap-monad.md` 3.2 (c); "change of representative").
-/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem mem_map_perm {π : FinPerm 𝔸} {B : Finset 𝔸} {a : 𝔸} :
    a ∈ B.map π.toEmbedding ↔ π⁻¹ a ∈ B :=
  proof_mem_map_perm

/-- A finite set `B` can be moved off any finite set `D` by a permutation that moves only the
names of `B` and their images. -/
theorem exists_fresh_swap (B D : Finset 𝔸) :
    ∃ ρ : FinPerm 𝔸, (∀ a, a ∉ B → a ∉ B.map ρ.toEmbedding → ρ a = a) ∧
      Disjoint (B.map ρ.toEmbedding) D :=
  proof_exists_fresh_swap B D

/-- A finite set `B` can be moved off any finite set `D` by a permutation that fixes a finite
set `F` disjoint from `B`. -/
theorem exists_fresh_perm (B F D : Finset 𝔸) (h : Disjoint B F) :
    ∃ ρ : FinPerm 𝔸, (∀ a ∈ F, ρ a = a) ∧ Disjoint (B.map ρ.toEmbedding) D :=
  proof_exists_fresh_perm B F D h

/-- The names of `π · x` are the images of the names of `x`. -/
theorem map_supp (π : FinPerm 𝔸) (x : X) : (supp x).map π.toEmbedding = supp (π • x) := by
  ext a
  rw [mem_map_perm, mem_supp_smul]

/-- Equivalence of representatives `(B, x)` of an element `νB. x`. -/
def ResRel (p q : Finset 𝔸 × X) : Prop :=
  ∃ π : FinPerm 𝔸, π • p.2 = q.2 ∧
    ∀ a ∈ supp p.2, (a ∉ p.1 → π a = a) ∧ (a ∈ p.1 ↔ π a ∈ q.1)

namespace ResRel

theorem refl (p : Finset 𝔸 × X) : ResRel p p :=
  ⟨1, one_smul _ _, fun _ _ => ⟨fun _ => rfl, Iff.rfl⟩⟩

end ResRel

end SSA.Nom
