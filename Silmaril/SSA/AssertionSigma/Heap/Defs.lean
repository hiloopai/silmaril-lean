module

public import Silmaril.SSA.AssertionSigma.Reachability.Thms
public import Silmaril.SSA.AssertionPowerset.Heap.Thms
public import Silmaril.Semantics.Relational.UB.Thms

/-! # Fault exits and observable heap assertions (*SSA v2*, `lab-sigma.md` §§3–6) -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

open Silmaril.Relational.UB

universe u
variable {H X E : Type u}

/-- Ordinary results and errors are separate exits. E can record the faulting heap. -/
def tagged (r : Explicit X E) : Set (X ⊕ E) := exits r.results r.reasons

/-- The catastrophic carrier has already forgotten the faulting heap and any
ordinary results. Its canonical representative at fault is the largest set. -/
def reified (c : AssertionPowerset.Beh H X) (h : H) : Set ((X × H) ⊕ PUnit) :=
  tagged (Catastrophic.reify (c h))

/-- Observable assertions in the extension order of the original separation algebra. -/
def heapOpen (H : Type u) [SSA.SepAlg H] : Tests H :=
  {P | ∀ ⦃h f w⦄, SSA.SepAlg.Join h f w → h ∈ P → w ∈ P}

/-- Intuitionistic implication checks every extension of the current heap. -/
def heapImp [SSA.SepAlg H] (P Q : Set H) : Set H :=
  {h | ∀ f w, SSA.SepAlg.Join h f w → w ∈ P → w ∈ Q}

open AssertionPowerset (Heap)

/-- Allocate with the powerset allocator and discard the returned address. -/
def leak {L V : Type} [DecidableEq L] (v : V) (h : Heap L V) : Set (Heap L V) :=
  Prod.snd '' (Heap.alloc v h).forget

end Silmaril.SSA.AssertionSigma
