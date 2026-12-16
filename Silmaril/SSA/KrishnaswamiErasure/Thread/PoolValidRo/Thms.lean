module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms
import Silmaril.Proofs.SSA.KrishnaswamiErasure.Thread.PoolValidRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidRo.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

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
  {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **Valid on runs for two postconditions is valid for their intersection.** -/
theorem ValidRuns.inter (h : ValidRuns M sem Post Sp D c p) (h' : ValidRuns M sem Post' Sp D c p) :
    ValidRuns M sem (fun D' => Post D' ∩ Post' D') Sp D c p :=
  ValidRuns.proof_inter h h'

/-- **A tree `ret x` that is valid on runs has its result in the postcondition**, knowing some
names that have `D`.  The part has no token. -/
theorem ValidRuns.ret_mem (hW : NomSepAlg.W1 𝔸 W) {x : X} {w : W}
    (h : ValidRuns M sem Post (fun _ => ∅) D (Tree.ret x) (w, (emp : Tok 𝔸 Fml))) :
    ∃ D', D ⊆ D' ∧ (x, ((w, (emp : Tok 𝔸 Fml)) : Part 𝔸 W Fml)) ∈ Post D' :=
  ValidRuns.proof_ret_mem hW h

end Pool

end SSA
