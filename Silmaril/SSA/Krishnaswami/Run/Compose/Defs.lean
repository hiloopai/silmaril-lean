module

public import Silmaril.SSA.Krishnaswami.Run.Names.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Compose.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs compose (lab-assertions-theory.md 3.4 (a)), for runs that exit

For `c ∈ T X` and a finitely supported `d : X → T Y`:

* `Exits.bind`: a run of `c` that exits at `x`, with names avoiding `d`, followed by a run of
  `d x` that exits, is a run of `c ; d` that exits.
* `Exits.of_bind`: every run of `c ; d` that exits has the outcome of such a composite.

`FunSupports s d` says that the finite set `s` supports the function `d`: a permutation that
fixes `s` commutes with `d`.

Not here: the same for runs that fault, are blocked or diverge, and the formula for
`out(c ; d, w)`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

/-- `s` supports the function `d`: every permutation that fixes `s` pointwise commutes with
`d`. -/
def FunSupports {𝔸 : Type*} {X Y : Type*} [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y]
    (s : Set 𝔸) (d : X → Y) : Prop :=
  ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ x, π • d x = d (π • x)

end SSA
