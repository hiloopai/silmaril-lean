module

public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.PoolAdequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedRA.PoolAdequacy

/-!
# From SC run validity and scheduler totality to a native RA triple

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/PoolAdequacy.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded RA guide](../../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

public section

namespace SSA.V933cfb5a.RAV

open Nom SepAlg SSA.RAV SSA.Pool SSA.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]
  {R : Over M Mem} {P : Set W}
  {Fml : Type} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {𝒬 : Set (X × Part 𝔸 W Fml)}

/-- Run validity supplies the framed return post and excludes RA faults. An SC scheduler
total triple at any post on the same input excludes divergence and deadlock. -/
theorem validRuns_poolTripleTotalV {Q₀ : Set (X × W)}
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧
      ValidRuns M sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q₀) :
    R.PoolTripleTotalV (St.init (Tree.forget c)) (R.upPre P)
      (plusR (R.upQ (fun _ => 𝒬) ∅)) :=
  Proofs.validRuns_poolTripleTotalV hs ht

end SSA.V933cfb5a.RAV
