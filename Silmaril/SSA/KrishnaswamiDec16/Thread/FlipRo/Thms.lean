module

public import Silmaril.SSA.KrishnaswamiDec16.Par.Flip.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.FlipRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/FlipRo.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# `flip` is not read-only (notes/concurrent/ghost.md, "`ro` and `flip`")

`Ψ_ro` for threads, `Machine.psiRo` (`Thread/PsiRo.lean`), says that the tree agrees along frames
with `⊥` or with one `ret`.  The action `flip` of a machine with a choice (`Par/Flip.lean`) does
not have it: it exits with either result.

* `Sched.not_psiRo`: `flip` does not have `Ψ_ro`, at any part and with any names known.

With `Sched.not_ro` (the reading of `Run/Behave.lean`) and `Sched.not_duplicate` (the rule
`duplicate` is false of `flip`), both in `Par/Flip.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

/-- **`flip` does not have `Ψ_ro`**, as `psiRo` reads it: in the frame `emp` the tree exits with
either result, so it agrees with neither `⊥` nor one `ret`. -/
theorem Sched.not_psiRo (𝒮 : M.Sched) (hE : M.Equivariant) (D : Finset 𝔸) (h : W) :
    ¬ M.psiRo (S.R 𝒮.ch) D (Tree.op 𝒮.ch) h :=
  Sched.proof_not_psiRo 𝒮 hE D h

end Machine

end SSA
