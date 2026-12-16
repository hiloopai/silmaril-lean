module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHolesAdequacy.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `lab-assertions-threads.md` §10.5.
Closed tests for the disjunction criterion, specialized to the pinned
grammar of programs with holes. -/

@[expose] public section

universe u v

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 W Fml : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : HoleTy 𝔸 W Fml H} {s : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {ι : Type v}

/-- The preconditions can overlap. The replies and postconditions are
unchanged. Two alternatives give disjunction, a family gives existential
choice of input with witness-independent filling and postcondition. -/
def HoleTy.unionPre (ty : HoleTy 𝔸 W Fml H)
    (P : ι → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml)) : HoleTy 𝔸 W Fml H :=
  { ty with pre := fun k z => {p | ∃ i, p ∈ P i k z} }

/-- One fiber of a closed scheduler observation. The initial split,
support and stop clauses are those in `Fill.CtxEq`. Different tests
can have different result types. -/
def Fill.testSets (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (ty : HoleTy 𝔸 W Fml H) (s : Finset 𝔸) : Set (Set (Fill 𝔸 S Fml H)) :=
  {U | ∃ (X : Type u) (_ : Nominal 𝔸 X)
      (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W)
      (o : Option (Set (Option (Res 𝔸 (X × W))))),
    Holed M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) ∧
    s ⊆ D ∧ supp h ⊆ D ∧ supp g ⊆ D ∧ Join h g w ∧
    U = {r | M.withSched.out (run (St.init (Tree.forget (Φ r)))) w = o}}

/-- All the closed test fibers containing a filling. -/
def Fill.answers (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (ty : HoleTy 𝔸 W Fml H) (s : Finset 𝔸) (r : Fill 𝔸 S Fml H) : Set (Set (Fill 𝔸 S Fml H)) :=
  {U | U ∈ Fill.testSets M sem ty s ∧ r ∈ U}

end SSA.Pool
