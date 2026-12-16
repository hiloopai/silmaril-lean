module

public import Silmaril.SSA.Refinement.NoFault.Validity.Thms
import Silmaril.Proofs.SSA.Refinement.NoFault.Split

/-!
# Splitting a pool on fault-free runs

Adaptation of **Neel Krishnaswami**'s `Step.split_right` and `split_sim`
(*ssa-v2*, `lean/SSA/Thread/PoolBeside.lean`, revised public port).
The slot and move arguments are his. The new base case and invariant
implement `notes/concurrent/refinement.md` §4.11 (O1), revision
`a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Refinement.NoFault

open Nom SepAlg Pool Pool.LocalOutcomes
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- Move a sibling step into the environment using only support and the local node check. -/
theorem split_right (hW : NomSepAlg.W1 𝔸 W) {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (hf : ¬ ThreadFault M sem D (σ.tok.val s) c p)
    (hd : Disjoint B D) (hs₂ : σ₂.pool.val s = some (c, p)) :
    ∃ σ₂' g₁' l σ₁', BStep M sem σ₂ s B N l σ₂' ∧ BigJoin (σ₂'.part g) σ₂'.slots g₁' ∧
      Move sem σ₁ g₁ l σ₁' g₁' ∧ Split σ' σ₁' σ₂' :=
  Proofs.split_right hW h hsp hside hF hc hf hd hs₂

variable {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- O1 for open pools. The invariant needs no continuation safety at hypothetical parts. -/
theorem split_sim (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Known E u.1 u.2.1 u.2.2 ∧ Free M sem E u) :=
  Proofs.split_sim hW

end SSA.Refinement.NoFault
