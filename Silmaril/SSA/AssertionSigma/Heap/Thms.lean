module

public import Silmaril.SSA.AssertionSigma.Heap.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Heap

/-! # Comparing observable exits and heap tests with the powerset model -/

public section

namespace Silmaril.SSA.AssertionSigma

open Silmaril.Relational.UB SSA.SepAlg

universe u

variable {H X E : Type u}

/-- Forbid the error exit. Universal safety then factors through catastrophic collapse. -/
theorem tagged_wp (r : Explicit X E) (Q : Set X) :
    tagged r ⊆ exits Q ∅ ↔ Catastrophic.wp (· ∈ Q) r.collapse :=
  Proofs.tagged_wp r Q

theorem liberal_reified (c : AssertionPowerset.Beh H X) (Q : Set (X × H)) :
    liberal (reified c) (exits Q ∅) = {h | Catastrophic.wp (· ∈ Q) (c h)} :=
  Proofs.liberal_reified c Q

variable [SSA.SepAlg H] {P Q U : Set H}

/-- The same frame and the exclusion of faults are essential to this comparison. -/
theorem framed_wp (c : AssertionPowerset.Beh H X) (Q : AssertionPowerset.Post H X) :
    AssertionPowerset.wp c Q = {h | ∀ g w, Join h g w →
      w ∈ liberal (reified c) (exits {p | ∃ h', h' ∈ Q p.1 ∧ Join h' g p.2} ∅)} :=
  Proofs.framed_wp c Q

/-- Every framed powerset equation implies agreement on any smaller vocabulary. -/
theorem powerset_agrees {c d : AssertionPowerset.Beh H X} (h : AssertionPowerset.Agree P c d)
    (B : Tests ((X × H) ⊕ PUnit)) :
    Agrees B (star P Set.univ) (reified c) (reified d) :=
  Proofs.powerset_agrees h B

theorem heapOpen_sUnion {S : Set (Set H)} (h : S ⊆ heapOpen H) : ⋃₀ S ∈ heapOpen H :=
  Proofs.heapOpen_sUnion h

theorem heapOpen_sInter {S : Set (Set H)} (h : S ⊆ heapOpen H) : ⋂₀ S ∈ heapOpen H :=
  Proofs.heapOpen_sInter h

theorem heapOpen_imp (P Q : Set H) : heapImp P Q ∈ heapOpen H :=
  Proofs.heapOpen_imp P Q

theorem heap_imp_adj (h : U ∈ heapOpen H) : U ⊆ heapImp P Q ↔ U ∩ P ⊆ Q :=
  Proofs.heap_imp_adj h

theorem heapOpen_star (P : Set H) (q : Q ∈ heapOpen H) : star P Q ∈ heapOpen H :=
  Proofs.heapOpen_star P q

theorem heapOpen_wand (P : Set H) (q : Q ∈ heapOpen H) :
    AssertionPowerset.wand P Q ∈ heapOpen H :=
  Proofs.heapOpen_wand P q

theorem heapOpen_emp : star ({emp} : Set H) Set.univ = Set.univ :=
  Proofs.heapOpen_emp

theorem closed_contains_emp (h : Pᶜ ∈ heapOpen H) (p : P.Nonempty) : emp ∈ P :=
  Proofs.closed_contains_emp h p

variable {L V : Type}

open AssertionPowerset (Heap)

theorem pointsTo_open (l : L) (v : V) :
    {h : Heap L V | h.get l = some v} ∈ heapOpen (Heap L V) :=
  Proofs.pointsTo_open l v

/-- A closed precondition sufficient for an initial read must be empty. -/
theorem no_closed_read {P : Set (Heap L V)} (l : L) (h : Pᶜ ∈ heapOpen (Heap L V))
    (safe : ∀ w ∈ P, Heap.read l w ≠ ⊤) : P = ∅ :=
  Proofs.no_closed_read l h safe

/-- The initial leak can allocate a fresh cell. Monotonicity of the suffix
on the observed postconditions is the locality assumption actually used. -/
theorem leak_refinement [DecidableEq L] [Infinite L] (v : V) {B : Tests X} {r : Heap L V → Set X}
    (hr : Observable (heapOpen (Heap L V)) B r) : Refines B Set.univ r (seq (leak v) r) :=
  Proofs.leak_refinement v hr

/-- An observable extra cell witnesses strictness, even if its name never escapes. -/
theorem leak_strict [DecidableEq L] (i : L) (v : V) :
    ¬ Refines (heapOpen (Heap L V)) Set.univ (leak v) (fun h => {h}) :=
  Proofs.leak_strict i v

/-- With no error tag, both divergence and an error-only behaviour have
empty results. An explicit error continuation distinguishes the two. -/
theorem error_detectable (e : E) :
    (Explicit.undefined (Result := X) e).results = ∅ ∧
    Sum.inr e ∈ tagged (Explicit.undefined (Result := X) e) ∧
    Sum.inr e ∉ tagged (Explicit.defined (Reason := E) (∅ : Set X)) :=
  Proofs.error_detectable e

end Silmaril.SSA.AssertionSigma
