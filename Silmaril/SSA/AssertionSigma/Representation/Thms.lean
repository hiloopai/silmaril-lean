module

public import Silmaril.SSA.AssertionSigma.Representation.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Representation

/-! # Observable covers, may-transformers and partial maps -/

public section

namespace Silmaril.SSA.AssertionSigma

variable {X Y : Type*} {B : Tests Y} {F : Set Y → Set X} {r : X → Set Y}

/-- The largest representing relation is unique up to observational closure. -/
theorem kernel_eq_hull (h : Represents B F r) (x : X) : kernel B F x = hull B (r x) :=
  Proofs.kernel_eq_hull h x

theorem represents_kernel (h : PreservesCovers B F) : Represents B F (kernel B F) :=
  Proofs.represents_kernel h

/-- Representation for an arbitrary family of tests, even without all joins. -/
theorem covers_iff_represents : PreservesCovers B F ↔ ∃ r, Represents B F r :=
  Proofs.covers_iff_represents

/-- In a topology or a powerset the cover condition is exactly join preservation. -/
theorem unions_iff_covers (hu : ∀ S ⊆ B, ⋃₀ S ∈ B) :
    PreservesUnions B F ↔ PreservesCovers B F :=
  Proofs.unions_iff_covers hu

/-- On sets the representing relation is literally unique. -/
theorem powerset_representation :
    PreservesUnions Set.univ F ↔ ∃! r, Represents Set.univ F r :=
  Proofs.powerset_representation

theorem graph_inter (f : X → Option Y) : PreservesInter B (may (graph f)) :=
  Proofs.graph_inter f

section Topology

variable [TopologicalSpace Y]

theorem hull_opens (K : Set Y) : hull (opens Y) K = closure K :=
  Proofs.hull_opens K

/-- Over topological opens the canonical outcome sets are closed. -/
theorem closed_representation (h : PreservesUnions (opens Y) F) :
    Represents (opens Y) F (kernel (opens Y) F) ∧ ∀ x, IsClosed (kernel (opens Y) F x) :=
  Proofs.closed_representation h

/-- Binary meets correspond to preirreducibility, allowing empty outcome sets. -/
theorem inter_iff_preirreducible (e : Represents (opens Y) F r) :
    PreservesInter (opens Y) F ↔ ∀ x, IsPreirreducible (r x) :=
  Proofs.inter_iff_preirreducible e

theorem partial_unique [T0Space Y] {f g : X → Option Y}
    (e : Represents (opens Y) F (graph f)) (e' : Represents (opens Y) F (graph g)) :
    f = g :=
  Proofs.partial_unique e e'

/-- Existence needs quasi-sobriety. T₀ gives uniqueness separately. -/
theorem partial_representation [QuasiSober Y] :
    PreservesUnions (opens Y) F ∧ PreservesInter (opens Y) F ↔
      ∃ f : X → Option Y, Represents (opens Y) F (graph f) :=
  Proofs.partial_representation

/-- Even one input suffices to force the extra spatial hypothesis of §4.2. -/
theorem quasiSober_iff_representation :
    QuasiSober Y ↔ ∀ F : Set Y → Set Unit, PreservesUnions (opens Y) F →
      PreservesInter (opens Y) F → ∃ f : Unit → Option Y, Represents (opens Y) F (graph f) :=
  Proofs.quasiSober_iff_representation

/-- Taking the discrete topology recovers exactly §4.2 on sets. -/
theorem powerset_partial_representation {Z : Type*} {G : Set Z → Set X} :
    PreservesUnions Set.univ G ∧ PreservesInter Set.univ G ↔
      ∃! f : X → Option Z, Represents Set.univ G (graph f) :=
  Proofs.powerset_partial_representation

/-- The domain is open and the partial function is continuous there:
the inverse image of every open is already open in X. -/
theorem open_partial_representation [TopologicalSpace X] [QuasiSober Y] [T0Space Y]
    (h : ∀ U, IsOpen U → IsOpen (F U)) (j : PreservesUnions (opens Y) F)
    (m : PreservesInter (opens Y) F) :
    ∃! f : X → Option Y, Represents (opens Y) F (graph f) ∧
      Observable (opens X) (opens Y) (graph f) :=
  Proofs.open_partial_representation h j m

end Topology

/-! The demonic reading on unrestricted sets. -/

/-- On powersets, preserving finite meets (including top) and directed
joins characterizes demonic liberal choice among finitely many outcomes. -/
theorem demonic_finite :
    F Set.univ = Set.univ ∧ PreservesInter Set.univ F ∧ PreservesDirected F ↔
      ∃ r : X → Set Y, (∀ x, (r x).Finite) ∧ F = liberal r :=
  Proofs.demonic_finite

end Silmaril.SSA.AssertionSigma
