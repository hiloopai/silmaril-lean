module

public import Silmaril.SSA.RecordBasis.Thms

/-! # Witnesses in Neel Krishnaswami’s base existential equation

These new tests concern the original standard model and calculus.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.RecordBasis

open Ref Nom SSA.Std RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

/-- At any admitted input, all available witnesses are related by
permutations fixing the environment, argument and entire owned heap
as values. This does not require an equivariant choice of a name. -/
def OneOrbit (P : Assn (model N) (A :: Y :: Γ)) : Prop :=
  ∀ γ x w y z, w ∈ P.sat ((γ, y), x) → w ∈ P.sat ((γ, z), x) →
    ∃ π : FinPerm N, π • γ = γ ∧ π • x = x ∧ π • w = w ∧ π • y = z

/-- Single-entry existential failure with minimal heaps and a single
witness orbit per input. The stoup has one unrestricted exit. -/
def OrbitFailure (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (Y : sig.Ty) : Prop :=
  ∃ (C A : sig.Ty) (t u : RTm (model N) Γ (.arr C) (.lab (.arr A)))
    (P : Assn (model N) (A :: Y :: Γ)),
    let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
    Antichain (hidden P) ∧ OneOrbit P ∧ EqAt L.wk t.wk u.wk P ∧ ¬ EqAt L t u (hidden P)

/-- Additional failure test when the binary rule holds. Every admitted
witness misses at least one argument name, and every admitted input
allows a different argument at a compatible heap. -/
def AmbiguousFailure (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (Y : sig.Ty) : Prop :=
  ∃ (C A : sig.Ty) (t u : RTm (model N) Γ (.arr C) (.lab (.arr A)))
    (P : Assn (model N) (A :: Y :: Γ)),
    let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
    Antichain (hidden P) ∧ OneOrbit P ∧ (visible P).Entails .bot ∧
      (hidden P).Entails (ambiguous (hidden P)) ∧
      EqAt L.wk t.wk u.wk P ∧ ¬ EqAt L t u (hidden P)

end SSA.RecordBasis
