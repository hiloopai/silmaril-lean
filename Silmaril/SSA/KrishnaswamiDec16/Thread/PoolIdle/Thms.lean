module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolIdle.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolIdle

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolIdle.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A pool is the rest of it, which has the table, and one of its threads with its run token,
side by side. -/
theorem Split.start_right {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (hto : t ∉ σ.out.dom) :
    Split σ ((σ.dropThr t).dropTok t) (Cfg.one Tbl.nil t c p (σ.tok.val t)) :=
  Split.proof_start_right ht hto

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 X] in
/-- The system of `σ₁` beside `E` with a pool that does not run has the steps of `σ₁` and the moves
of `E`. -/
theorem sys_idle (E : Env 𝔸 W Fml X) : sys M sem (E.idle S sem) = (W3 M sem E).alone := rfl

/-- **The environment with a pool that does not run has names**, if `E` has. -/
theorem Env.Named.idle
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    (E.idle S sem).Named G :=
  Env.Named.proof_idle hsem hN

end Pool

end SSA
