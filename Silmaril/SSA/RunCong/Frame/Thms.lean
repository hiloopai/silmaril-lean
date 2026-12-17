module

public import Silmaril.SSA.RunCong.Frame.Defs
import Silmaril.Proofs.SSA.RunCong.Frame.Threads

/-!
# Frame congruence on SC runs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, row 3, at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
New Silmaril proofs, 17 December 2026. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/run-cong-frame.md`.
-/

public section
namespace SSA
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A}
  {c c' : Tree (thrSigF A F S).R X} {p f pf : Part A W F}

/-- Move a frame from a common observer back to the distinguished thread
or its result, preserving all five pool observations. -/
theorem RunCong.Frame.transport {E : Pool.Env A W F X} {t : A} {σ σ' τ τ' : Cfg A S W F X}
    {q : E.Q} {z : E.Q × Option (Part A W F)}
    (left : RunCong.Frame.Rel M sem E t f (D, σ, q) (D, τ, z))
    (right : RunCong.Frame.Rel M sem E t f (D, σ', q) (D, τ', z))
    (order : PoolLeR M sem (E.framed sem t f) D τ τ' z) :
    PoolLeR M sem E D σ σ' q :=
  RunCong.Frame.Proofs.transport left right order

/-- Frame the five-clause return order. Its two `ValidRuns` fields
supply the invariants for both simulations. -/
theorem Pool.LeRet.frame_runs (hW : NomSepAlg.W1 A W)
    (hsem : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (h : LeRet M sem D c c' p) (hpf : Join p f pf) : LeRet M sem D c c' pf :=
  RunCong.Frame.Proofs.frame_runs hW hsem h hpf

/-- Stage 2, row 3. Run equivalence of threads with empty stop post
persists at every compatible extension of their part. -/
theorem Pool.EquivRet.frame_runs (hW : NomSepAlg.W1 A W)
    (hsem : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (h : EquivRet M sem D c c' p) (hpf : Join p f pf) : EquivRet M sem D c c' pf :=
  ⟨Pool.LeRet.frame_runs hW hsem h.1 hpf, Pool.LeRet.frame_runs hW hsem h.2 hpf⟩

end SSA
