module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawNewlock.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **The pool of the left comes by two steps to the pool of the right**, knowing more: the
`newlock`, with a lock that is new, and the `destroy`. -/
theorem nd_sreachRev {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ (newlockN R fun ℓ => destroyN ℓ r) p)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) :=
  proof_nd_sreachRev hs hF

/-- **`newlock-destroy`.**  `let ℓ = newlock[R]; destroy ℓ; r ≃ r`, at each part with which both are safe.
The thread may stop with a part of `Sp`. -/
theorem EquivSRev.newlock_destroy (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    EquivSRev M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p :=
  EquivSRev.proof_newlock_destroy hW hE hsem hs hs'

end Pool

end SSA
