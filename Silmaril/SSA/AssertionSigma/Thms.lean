module

public import Silmaril.SSA.AssertionSigma.Heap.Thms
public import Silmaril.SSA.AssertionSigma.Limits.Thms
public import Silmaril.SSA.AssertionSigma.Rules.Thms
public import Silmaril.SSA.AssertionSigma.Internal.Thms

/-!
# Answers in a dominance

New results for Neel Krishnaswami's *SSA v2*, `notes/lab-sigma.md`.
The instances below specialize the continuous λ_lab model to four
spaces of answers. See the README for hypotheses and counterexamples.
-/

public section

namespace Silmaril.SSA.AssertionSigma

variable {H : Type*}

instance : ChainClosed (Set.univ : Tests H) where
  empty_mem := trivial
  union_mem _ := trivial

instance [TopologicalSpace H] : ChainClosed (opens H) where
  empty_mem := isOpen_empty
  union_mem c := isOpen_iUnion (fun i => (c i).property)

instance [Preorder H] : ChainClosed (upper H) where
  empty_mem _ _ _ h := h.elim
  union_mem c _ _ ab h := by
    obtain ⟨n, e⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨n, (c n).property ab e⟩

instance [SSA.SepAlg H] : ChainClosed (heapOpen H) where
  empty_mem _ _ _ _ h := h.elim
  union_mem c _ _ _ j h := by
    obtain ⟨n, e⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨n, (c n).property j e⟩

end Silmaril.SSA.AssertionSigma
