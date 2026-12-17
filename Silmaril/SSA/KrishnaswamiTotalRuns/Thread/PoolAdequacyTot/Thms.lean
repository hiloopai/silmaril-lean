module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalRuns.Thread.PoolAdequacyTot

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolAdequacyTot.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-- A closed lower tree inherits the upper tree's framed scheduler triple.
I0 rules out blocking at a defined base action. -/
theorem LeRet.tripleTotal_closed_runs (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {Pre : Set W}
    {𝒬 : Set (X × W)}
    (hle : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧ LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c'))) Pre 𝒬) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre 𝒬 :=
  LeRet.proof_tripleTotal_closed_runs hE hI hW1 hnb hle ht

/-- P1 with one upper tree that is totally safe at each admitted owned world. -/
theorem LeRet.run_tripleTotal_below [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {lvl : Fml → ℕ}
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬)
    {Pre : Set W}
    (hle : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧ LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      M.SafeDTotRev True sem lvl (retPost True 𝒬) (fun _ _ => ∅) D c'
        ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) :=
  LeRet.proof_run_tripleTotal_below hE hI hW1 hnb h𝒬 hle H

end Pool

end SSA

namespace SSA.SC.Pool.LeRet
export _root_.SSA.Pool.LeRet (tripleTotal_closed_runs run_tripleTotal_below)
end SSA.SC.Pool.LeRet
