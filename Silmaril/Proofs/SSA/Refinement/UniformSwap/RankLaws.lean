module

public import Silmaril.SSA.Refinement.UniformSwap.RankSquare.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankTests
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms

/-!
# Testing indexed simulations and joined children

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Sys.MarkRank

variable {Z Z' : Type u}

variable {U : Sys Z} {V : Sys Z'} {s : Z} {t : Z'} {R : ℕ → Z → Z' → Prop} {n : ℕ}

namespace Proofs

theorem of_isim (sim : U.ISim V R) (h : R n s t) : Below U s V t := by
  apply of_paths (R := fun x y => ∃ i, R i x y) _ _ ⟨n, h⟩
  · rintro x y z ⟨i, r⟩ p
    obtain ⟨w, j, q, h'⟩ := sim.reach r p
    exact ⟨w, q, j, h'⟩
  · rintro x y z ⟨i, r⟩ m
    obtain ⟨j, b, w, e, bit, h'⟩ := sim.move i x y true z r m
    exact ⟨w, bit rfl ▸ e, j, h'⟩

end Proofs

end SSA.Sys.MarkRank
