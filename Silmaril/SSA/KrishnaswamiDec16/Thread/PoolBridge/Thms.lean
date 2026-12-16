module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolBridge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A pool beside `E`, as an environment of a tree of the model -/

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## The steps of the first segment -/

section Seg

variable {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}

/-- **A run of the first segment of `t` beside `E.seg` is, renamed, a run of the pool in which `t`
stays in its first segment.**  The pool knows more names than the run beside `E.seg` asks: the names
that a step or a move makes are moved off them by a permutation that fixes the names known at the
start, of which `t` is one. -/
theorem along_segD16 (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (htD : t ∈ D₀) :
    Sys.Sim (M.asys (X := Tree.End 𝔸 Fml S X) (E.seg S sem)) (segSys M sem E t)
      (AlongRel sem E t D₀) :=
  proof_along_segD16 hW hE hI hsem hN htD

end Seg

end Pool

end SSA
