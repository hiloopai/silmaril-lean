module

public import Silmaril.SSA.Krishnaswami.Nom.FinPerm.Thms
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Support.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Names, permutations and support (lab-assertions-lean.md §2, step 1)

The semantics of λ_lab with assertions is in nominal sets (`notes/lab-assertions.md` 5.1,
`notes/heap-monad.md` §1).  This file has the part of that theory which the later files use.

* `𝔸` is a type of names.  It is a parameter; the results that choose a new name ask that it
  is infinite.
* A permutation is one that moves finitely many names (`FinPerm 𝔸`, `SSA/Nom/FinPerm.lean`),
  as in `heap-monad.md` 1.1.
* `Nom.Supports s x`: every permutation that fixes `s` pointwise fixes `x`.
* `Nominal 𝔸 X`: an action of the permutations on `X` in which every element has a finite
  support.
* `Nom.supp x`: the least finite support of `x`.

Facts of `heap-monad.md` 1.1, with their names here.

```
(P1)  Supports.smul_eq_of_eqOn, smul_eq_of_eqOn_supp, smul_eq_of_fixes_supp
(P2)  mem_supp_smul
(P3)  supp_map_subset                     for an equivariant function
(P4)  supp_prod
(P5)  exists_perm_extend
```
-/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} {X Y : Type*}

/-- `s` supports `x`: every permutation that fixes `s` pointwise fixes `x`. -/
def Supports [MulAction (FinPerm 𝔸) X] (s : Set 𝔸) (x : X) : Prop :=
  ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → π • x = x

namespace Supports

variable [MulAction (FinPerm 𝔸) X] {s t : Set 𝔸} {x : X}

theorem mono (h : Supports s x) (hst : s ⊆ t) : Supports t x :=
  fun π hπ => h π fun a ha => hπ a (hst ha)

end Supports

/-- A nominal set: an action of the permutations of `𝔸` in which every element has a finite
support. -/
class Nominal (𝔸 : Type*) (X : Type*) extends MulAction (FinPerm 𝔸) X where
  /-- every element has a finite support -/
  exists_supports : ∀ x : X, ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x

/-! ## Instances -/

/-- Names are a nominal set. -/
instance [DecidableEq 𝔸] : Nominal 𝔸 𝔸 where
  smul π a := π a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  exists_supports a := ⟨{a}, fun π hπ => hπ a (by simp)⟩

/-- A discrete nominal set: one on which every permutation acts trivially.  For data that
contain no names. -/
@[reducible] def Nominal.discrete (𝔸 : Type*) (X : Type*) : Nominal 𝔸 X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  exists_supports _ := ⟨∅, fun _ _ => rfl⟩

end SSA.Nom
