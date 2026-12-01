module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree

/-! # Shared trees of pure sum queries with payload-keyed keys

`tree_iff` covers a shared finite tree `T` of cases on fixed declared-pure
sum queries. Internal keys may use the payloads bound by their ancestors and
may reuse the same operators. Each program fills `T`'s leaves with its own
lists of fixed pure non-product queries and product-calling bodies. Then
valid equality equals native equality, provided:
- every node key differs from its ancestors' keys, weakened to the node
  (`KeysOK`);
- every leaf query differs from the ancestors' keys, weakened to the leaf
  (`FillOK`).

These are syntactic conditions on typed keys. Keys may still alias at
particular inputs; only separated environments are used.

The proof is a finite-depth induction on `T`. Its premise is equal runs in
every admissible choice model compatible with the path, meaning the model
answers every ancestor key with the injection of the corresponding payload.
- At a node, the premise descends to both children.
- At a leaf, start from any admissible model and separated leaf environment.
  The path pins are folded into the model:
  - each pin is at an ancestor key evaluated at the restriction of the
    environment, and its answer is the extracted payload;
  - ancestor keys have distinct codes there, so later pins preserve earlier
    answers and admissibility.
- The leaf runs in the folded model equal those in the original model by key
  agreement, so the leaves reflect by `lists_reflect_runs`.
- Native case congruence rebuilds the tree.

Not covered:
- trees that differ between the two programs;
- leaf or node keys that exactly repeat an ancestor key. Leaf repeats are
  covered by `tree_repeats_iff` in `TreeRepeat`;
- effectful requests inside the tree, in particular request arguments that
  depend on pure payloads.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Completeness for shared trees of declared-pure sum queries. -/
theorem tree_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : SumTree Φ Δ) {C : Ty α}
    (F F' : T.Fill C) (hk : T.KeysOK pe .root) (hF : T.FillOK pe .root F)
    (hF' : T.FillOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  SumTreeProofs.tree_iff hps T F F' hk hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree
