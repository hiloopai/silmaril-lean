module

public import Silmaril.Computability.Complexity.Family.Defs
import Silmaril.Proofs.Computability.Complexity.Family

/-! # Nat-indexed families: membership, uniformity and multiples -/

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

namespace Family

@[simp] theorem mem_graph {F : Family} {m : Nat} : m ∈ graph F ↔ m.unpair.2 ∈ F m.unpair.1 :=
  Iff.rfl

@[simp] theorem pair_mem_graph {F : Family} {k n : Nat} : Nat.pair k n ∈ graph F ↔ n ∈ F k := by
  simp [graph]

@[simp] theorem mem_section {L : NatSet} {k n : Nat} : n ∈ «section» L k ↔ Nat.pair k n ∈ L :=
  Iff.rfl

@[simp] theorem section_graph (F : Family) (k : Nat) : «section» (graph F) k = F k := by
  ext n; simp

/-- A uniform family is pointwise in every section-closed class. -/
theorem Uniform.pointwise {K : Class} {F : Family} (closed : SectionClosed K)
    (uniform : Uniform K F) : Pointwise K F :=
  fun k => section_graph F k ▸ closed _ uniform k

theorem Pointwise.mono {K K' : Class} {F : Family} (sub : K ⊆ K') (h : Pointwise K F) :
    Pointwise K' F := fun k => sub (h k)

theorem Uniform.mono {K K' : Class} {F : Family} (sub : K ⊆ K') (h : Uniform K F) :
    Uniform K' F := sub h

/-- Uniform computability is computability of the graph language. -/
theorem uniformComputable_iff_graph {F : Family} :
    UniformComputable F ↔ ComputablePred (· ∈ graph F) :=
  Proofs.Computability.Complexity.Family.uniformComputable_iff_graph

/-- One decision procedure for all indices decides each index. -/
theorem UniformComputable.pointwise {F : Family} (h : UniformComputable F) :
    PointwiseComputable F :=
  Proofs.Computability.Complexity.Family.UniformComputable.pointwise h

end Family

@[simp] theorem mem_multiples {k n : Nat} : n ∈ multiples k ↔ k ∣ n := Iff.rfl

@[simp] theorem multiples_zero : multiples 0 = {0} := by
  ext n; simp [multiples]

@[simp] theorem multiples_one : multiples 1 = Set.univ := by
  ext n; simp [multiples]

theorem multiplesDecide_iff {k n : Nat} : multiplesDecide k n = true ↔ n ∈ multiples k := by
  simp [multiplesDecide, Nat.dvd_iff_mod_eq_zero]

/-- The multiples family is uniformly computable, via `Nat.mod`; index `0`
is included. -/
theorem multiples_uniformComputable : Family.UniformComputable multiples :=
  Proofs.Computability.Complexity.Family.multiples_uniformComputable

theorem multiples_pointwiseComputable : Family.PointwiseComputable multiples :=
  multiples_uniformComputable.pointwise

end Silmaril.Computability.Complexity.ClassSet
