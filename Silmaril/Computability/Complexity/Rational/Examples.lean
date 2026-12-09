module

public import Silmaril.Computability.Complexity.Family.Thms
public import Silmaril.Computability.Complexity.Rational.Thms
public import Silmaril.Computability.Complexity.RationalEffective.Thms
public import Silmaril.Computability.Complexity.SetThms

/-! # Examples: Nat-indexed families, rational transport and real cuts -/

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

/-! Multiples of `k`, uniformly in `k`, including `k = 0`. -/

example : multiples 0 = {0} := multiples_zero
example : multiples 1 = Set.univ := multiples_one
example : 6 ∈ multiples 3 := ⟨2, rfl⟩
example : multiplesDecide 3 7 = false := rfl
example : Family.UniformComputable multiples := multiples_uniformComputable
example (k : Nat) : ComputablePred (· ∈ multiples k) := multiples_pointwiseComputable k

/-- A uniform family is pointwise in any section-closed class. -/
example {K : Class} (closed : Family.SectionClosed K) (h : Family.Uniform K multiples) :
    Family.Pointwise K multiples :=
  h.pointwise closed

/-! The presentation `decodeRat`: `Nat.pair a b ↦ decodeInt a / (b + 1)`. -/

example : decodeInt 3 = -2 := rfl
example : decodeRat (Nat.pair 1 1) = -1 / 2 := by norm_num [decodeRat, decodeInt]
example : decodeRat (natCode 5) = 5 := decodeRat_natCode 5
example (q : ℚ) : decodeRat (encodeRat q) = q := decodeRat_encodeRat q

/-- Rational transport of the canonical binary `P`. -/
abbrev PRat : RatClass := pull decodeRat P

example {S : RatSet} : S ∈ PRat ↔ decodeRat ⁻¹' S ∈ P := Iff.rfl

/-- Embedding a Nat language needs the class to be closed under reading back
natural-number codes; preimage transport alone does not give it. -/
example {K : Class} (closed : RetractClosed K natRange natRetract) {L : NatSet} (h : L ∈ K) :
    natToRat L ∈ pull decodeRat K :=
  natToRat_mem_pull natEmbedding closed h

/-! Reals through strict lower cuts. -/

example (r : ℚ) : natCut decodeRat r = {m | decodeRat m < r} := natCut_ratCast decodeRat r
example {x y : ℝ} (h : natCut decodeRat x = natCut decodeRat y) : x = y :=
  natCut_decodeRat_injective h
example {x : ℝ} (h : RealIn decodeRat P x) : RealIn decodeRat EXPTIME x :=
  h.mono P_subset_EXPTIME
example : realClass decodeRat P ⊆ realClass decodeRat EXPTIME :=
  realClass_mono decodeRat P_subset_EXPTIME

/-! Effective instances, with every closure hypothesis discharged. -/

example : Family.Uniform computablePredClass multiples := multiples_uniform
example {L : NatSet} :
    natToRat L ∈ pull decodeRat computablePredClass ↔ L ∈ computablePredClass :=
  natToRat_mem_pull_computablePredClass_iff
example : RealIn decodeRat computablePredClass ((-3 / 7 : ℚ) : ℝ) := realIn_ratCast _
example : decodeRatSigned (Nat.pair 1 (Nat.pair 3 1)) = -3 / 2 := by
  norm_num [decodeRatSigned]
example {x : ℝ} :
    RealIn decodeRatSigned computablePredClass x ↔ RealIn decodeRat computablePredClass x :=
  realIn_decodeRatSigned_iff

end Silmaril.Computability.Complexity.ClassSet
