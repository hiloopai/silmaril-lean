module

public import Silmaril.SSA.RARelease.Sequence.Thms

/-! A single opening clock can reserve enough room for all branches. -/

@[expose] public section

namespace SSA.RARelease.Sequence

variable {n : ℕ} {V X : Type}

/-- Largest number of stores along any path. A read with no possible
reply contributes zero. -/
noncomputable def Prog.budget [Finite V] : Prog n V X → ℕ
  | .ret _ => 0
  | .get _ f => letI := Fintype.ofFinite V; Finset.univ.sup fun v => (f v).budget
  | .put _ _ k => k.budget + 1

/-- Reserve `b` vacant slots immediately before each occupied endpoint. -/
def padded (b : ℕ) (μ : RADKL.Mem n V) : RADKL.Tick n :=
  fun i t => (b + 1) * RADKL.rank μ i t + b

end SSA.RARelease.Sequence
