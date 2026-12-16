module

public import Silmaril.SSA.ExecutionComparison.Approximation.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Approximation

/-! New execution lemmas for Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ExecutionComparison.Approximation

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

open OmegaCompletePartialOrder

variable {P : S.Act → W → Prop} {c : Tree S.R X} {w : W} {n : ℕ}
  {o : Option (Res 𝔸 (X × W))}

/-- Forgetting length recovers exactly the port’s two finite judgments. -/
theorem counted : (∃ n, Finite M P c w n o) ↔ o.elim (M.Halts P c w) (M.ExitsTo c w) :=
  Proofs.counted

variable (he : M.Equivariant) (hi : M.NoInvent)
  (hp : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))

include he hi hp

/-- A finite list of path observations suffices, even for infinitely branching trees. -/
theorem certificate (h : Finite M P c w n o) (D : Finset 𝔸) :
    ∃ L : List (Path S.R), ∀ t : Tree S.R X, Supports (↑D : Set 𝔸) t →
      (∀ p ∈ L, c.val p ≤ t.val p) → Finite M P t w n o :=
  Proofs.certificate he hi hp h D

/-- Theory §3.4(c). Refining bottom preserves finite results and their length. -/
theorem mono (h : Finite M P c w n o) {t : Tree S.R X} {D : Finset 𝔸}
    (ht : Supports (↑D : Set 𝔸) t) (le : c ≤ t) : Finite M P t w n o :=
  Proofs.mono he hi hp h ht le

/-- Theory §3.4(c). A uniformly supported chain realizes each finite result at the same length. -/
theorem chain {C : Chain (Tree S.R X)} {D : Finset 𝔸}
    (hs : ∀ i, Supports (↑D : Set 𝔸) (C i)) (h : Finite M P (ωSup C) w n o) :
    ∃ i, Finite M P (C i) w n o :=
  Proofs.chain he hi hp hs h

end SSA.ExecutionComparison.Approximation
