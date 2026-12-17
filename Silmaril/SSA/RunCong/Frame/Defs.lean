module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/-!
# The frame relation for SC runs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, row 3, at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
This abbreviation selects his invariant for the new Silmaril proof.
See `NOTICES/KrishnaswamiSSA` for attribution.
-/

@[expose] public section
namespace SSA.RunCong.Frame
open Nom Pool

universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

/-- On the left the thread or its result owns the frame. On the right
the observer carries it until it takes the result. While the thread is
live, the invariant checks only states reachable on the right. -/
abbrev Rel (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (t : A) (f : Part A W F) :=
  FrRelOf E t f (fun D σ q _ _ => FrSound M sem E t f D σ q)

end SSA.RunCong.Frame
