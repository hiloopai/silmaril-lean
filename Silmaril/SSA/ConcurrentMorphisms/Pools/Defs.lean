module

public import Silmaril.SSA.ConcurrentMorphisms.Uniform.Thms
public import Silmaril.SSA.PoolBisim.Thms

/-! # Implementation maps as typed holes in Neel Krishnaswami's concurrent calculus -/

@[expose] public section

namespace SSA.ConcurrentMorphisms

open Nom Ref.ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S H : ActSig} {W Fml : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

/-- A machine program for each action instance. In the common runtime a
primitive is `Tree.op` and an implementation is its replacement tree. -/
noncomputable def filling (C : Code H S) : Pool.Fill 𝔸 S Fml H :=
  fun k x => Tree.thrF (C ⟨k, x⟩)

/-- A contract over the owned heap. Actions run without touching thread
or lock tokens. Clients can instead use any `Pool.HoleTy` and prove safety. -/
def heapType (P : H.Act → Set W) (Q : (a : H.Act) → Set (H.R a × W)) :
    Pool.HoleTy 𝔸 W Fml H where
  pre k x := {p | p.1 ∈ P ⟨k, x⟩}
  post k x _ := {z | (z.1, z.2.1) ∈ Q ⟨k, x⟩}

/-- A check at the precondition of each use, for every known name set. -/
def Implements (M : Machine 𝔸 S W) (ty : Pool.HoleTy 𝔸 W Fml H) (C A : Code H S) : Prop :=
  ∀ k x D p, supp (𝔸 := 𝔸) x ⊆ D → supp p ⊆ D → p ∈ ty.pre k x →
    Reduces M M D (C ⟨k, x⟩) p.1 (A ⟨k, x⟩) p.1

/-- Each primitive is split into a uniform path from each part of its
precondition. Check the path once at the names of the input and part.
The primitive and the path have the same result and final part. -/
def Splits (M : Machine 𝔸 S W) (C : Code S S) (P : S.Act → Set W)
    (Q : (a : S.Act) → Set (S.R a × W)) : Prop :=
  ∀ a h, h ∈ P a → ∃ x u, Path M (supp a ∪ supp h) (C a) h x u ∧
    Updates M a h x u ∧ (x, u) ∈ Q a

end SSA.ConcurrentMorphisms
