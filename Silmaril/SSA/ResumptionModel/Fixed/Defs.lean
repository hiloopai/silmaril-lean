module

public import Silmaril.SSA.ResumptionModel.Final.Thms

/-! # Bounded coalgebras over the actual wait-fixed named segments (G4) -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u

variable {𝔸 P L Fml X Y Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (𝔸 P L) in
abbrev positions (K : Type u) : Profile 𝔸 where
  I := P
  P _ := P
  L _ := L
  K _ := K

/-- Covariance of all three observation fields. Applying this also to the
inverse permutation gives reflection. -/
structure Renames (π : FinPerm 𝔸) (a b : Seg.NObs 𝔸 P L X) : Prop where
  exit : ∀ m x, (m, x) ∈ a.ex → (m, π • x) ∈ b.ex
  dead : ∀ d, d ∈ a.dead → π • d ∈ b.dead
  infinite : a.inf → b.inf

variable (Fml X Y) in
abbrev Transition (E : Seg.NEnv 𝔸 P L) := Y → (Seg.segN 𝔸 E).T (Head 𝔸 Fml X Y)

/-- Transitions commute with permutations fixing the environment names.
For an equivariant environment use the empty name set. -/
def Covariant (E : Seg.NEnv 𝔸 P L) (b : Transition Fml X Y E) : Prop :=
  ∀ (π : FinPerm 𝔸), (∀ a ∈ E.G, π a = a) → ∀ y p,
    Renames π ((b y).1.1 p) ((b (π • y)).1.1 (π • p))

/-- Comparison in the segment monad itself. -/
def SegmentHom (E : Seg.NEnv 𝔸 P L) (a : Transition Fml X Y E) (b : Transition Fml X Z E)
    (f : Arrow 𝔸 Y Z) : Prop :=
  ∀ y, b (f y) = (Seg.segN 𝔸 E).bind (a y) fun h => (Seg.segN 𝔸 E).ret (Head.map f h)

def EndBound (K : Type*) (E : Seg.NEnv 𝔸 P L) (a : Transition Fml X Y E) : Prop :=
  ∀ y p, Bounded K ((a y).1.1 p).ex

end Silmaril.SSA.ResumptionModel
