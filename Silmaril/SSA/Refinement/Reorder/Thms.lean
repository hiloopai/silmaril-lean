module

public import Silmaril.SSA.Refinement.Reorder.Defs
import Silmaril.Proofs.SSA.Refinement.Reorder.Local

/-! # Local action scheduling on the fault-free domain

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §4.12 (O3).
See `Defs` for the source revision and the exact endpoint guarantee. -/

@[expose] public section

namespace SSA.Refinement.Reorder

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

/-- Total safety is needed only for the local prefix. The pool may spawn,
block or diverge outside the prefix and only needs fit and no reachable fault. -/
theorem local_first (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Y : Type u} [Nominal 𝔸 Y] {tot : Prop} (ht : tot) {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml Y}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hsafe : M.SafeDTotRev tot sem lvl Q Sp D₀ c p m O)
    (hloc : Machine.Acts (M.LocalNode Fml) c) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {s : 𝔸} (k : Y → Tree (thrSigF 𝔸 Fml S).R X) (hD : D₀ ⊆ D) (hK : Known E D σ q)
    (hG : Fits sem σ (E.part q) ∧ Free M sem E (D, σ, q)) (hs : σ.pool.val s = some (c.bind k, p)) :
    First M sem E s D σ q c k :=
  Proofs.local_first hW hE hI hP hsem ht hsafe hloc k hD hK hG hs

end SSA.Refinement.Reorder
