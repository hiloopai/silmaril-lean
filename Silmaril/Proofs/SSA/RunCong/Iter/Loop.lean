module

public import Silmaril.SSA.RunCong.Iter.Defs
import Silmaril.Proofs.SSA.RunCong.Iter.Marked
import Silmaril.Proofs.SSA.RunCong.Iter.Rounds
import Silmaril.Proofs.SSA.RunCong.Iter.Silent

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Assemble the five SC observations at every named start.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

namespace Iter.Proofs

theorem of_rounds (H : RoundsHyp M sem J sd c c') {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) : LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have hf := finite H hsd ha hm
  refine ⟨validL H hsd ha hm, validR H hsd ha hm, ⟨hf.ends, hf.covers, ?_, ?_⟩, stuck H hsd ha hm⟩
  · intro E _ D' q t T o hD hK _ hfit q' hd
    exact silent H (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD)) (H.hJ D D' hD hm) hK hfit q' hd
  · intro E _ D' q t T o hD hK _ hfit hi
    exact marked H (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD)) (H.hJ D D' hD hm) hK hfit hi

end Iter.Proofs

end SSA.Pool
