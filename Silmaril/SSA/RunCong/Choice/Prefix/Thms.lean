module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
import Silmaril.Proofs.SSA.RunCong.Choice.Prefix

/-!
Run validity of a lifted base prefix before a continuation.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Pool

variable {Y : Type u} [Nominal 𝔸 Y]

/-- A supported lifted base prefix of a run-valid sequencing is itself valid for any result.
No property of the machine or of the continuation is required. -/
theorem ValidRuns.thrF_of_bind
    {b : Tree S.R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} (hb : Supports (↑D : Set 𝔸) b)
    (h : ValidRuns M sem Post (fun _ => ∅) D (Tree.bind (Tree.thrF b) d) p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b) p :=
  RunChoice.thrF_of_bind hb h

end Pool
end SSA
