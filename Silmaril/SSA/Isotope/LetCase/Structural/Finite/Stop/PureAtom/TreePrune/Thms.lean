module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune

/-! # Shared sum trees whose nodes repeat ancestor keys

`tree_prune_iff` removes the last syntactic key condition of `tree_iff`.
Any node or leaf key may now exactly repeat an ancestor key, weakened to it.
It is enough that every node operator is declared pure (`NodesPure`) and
that the leaves satisfy `LeafOK`.

`tree_prune` is the native step. The tree is pruned to a tree whose node
keys avoid their ancestors' keys (`KeysOK`). The pruned tree is chosen
before any fill, so it depends on the tree only. Every fill is then natively
a fill of the pruned tree.

Pruning runs in rounds.
- **Read scrutinees.** Every node scrutinee repeating an ancestor key is read
  as the ancestor's payload injection. At each ancestor the whole subtree is
  the instantiation of a hole form, whose hole slot is threaded through every
  descendant branch. `case_known` fills the hole only under that ancestor's
  own case.
- **Prune.** A node whose scrutinee is now `inl a` or `inr a`, for an
  ancestor payload variable `a`, is replaced by its known branch (case and
  let beta). That branch is renamed by the typed contraction that sends its
  own payload slot to `a`. A renaming merges two slots; no symbolic
  substitution is introduced.
- **Repeat.** Contraction can create new exact repeats, for example a deeper
  key on the pruned payload that becomes an ancestor key. Rounds repeat
  until the tree size stops decreasing; then no node key repeats an ancestor
  key.

Then `tree_repeats_iff` applies to the pruned tree, and validity transfers
by soundness.

Not covered: trees that differ between the two programs, and effectful
requests inside the tree.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n}

/-- Pruning: one tree, independent of the fills, avoids every ancestor key at
its nodes, and every fill is natively a fill of it. -/
theorem tree_prune (T : SumTree Φ Δ) (hP : T.NodesPure pe) :
    ∃ T' : SumTree Φ Δ, T'.KeysOK pe .root ∧ ∀ {C : Ty α} (F : T.Fill C), T.LeafOK pe F →
      ∃ G : T'.Fill C, Equiv pe Γ₀ Δ (T.term F) (T'.term G) C ∧ T'.LeafOK pe G :=
  TreePruneProofs.prune_exists T hP

/-- Completeness for shared trees whose nodes and leaves may repeat ancestor
keys. -/
theorem tree_prune_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T : SumTree Φ Δ) {C : Ty α}
    (F F' : T.Fill C) (hP : T.NodesPure pe) (hF : T.LeafOK pe F) (hF' : T.LeafOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  TreePruneProofs.tree_prune_iff hps T F F' hP hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree
