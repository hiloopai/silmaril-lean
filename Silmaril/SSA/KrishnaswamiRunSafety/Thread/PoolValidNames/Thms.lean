module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidNames.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **At a result the names of the part are known**, on runs.  A tree that is valid on runs for
`Post` is valid for the results of `Post` whose part has its names among the names known: a result
is in the outbox of a state of a run, and the names of such a state are known. -/
theorem ValidRuns.names (hW : NomSepAlg.W1 𝔸 W) (h : ValidRuns M sem Post Sp D c p) :
    ValidRuns M sem (fun D' => {y | y ∈ Post D' ∧ supp y.2 ⊆ D'}) Sp D c p :=
  ValidRuns.proof_names hW h

end Pool

end SSA
