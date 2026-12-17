module

public import Silmaril.SSA.DeterministicThrough.Base.Thms
public import Silmaril.SSA.DeterministicThrough.Order.Thms
public import Silmaril.SSA.DeterministicThrough.Reservation.Thms
import Silmaril.Proofs.SSA.DeterministicThrough.Witness

/-! Neel Krishnaswami's §7.14 (T6) for single-witness determinacy. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {c : Tree (thrSigF A F S).R X}
  (hi : M.NoInvent) (hm : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)

include hw he hs hi hm h0

/-- (T6) A single deterministic base bound suffices for clean returns and replay.
The starting thread must be supported, but the part may use further names. -/
theorem DetThruDone.of_single (hc : Supports (↑D : Set A) c) (det : DetR M sem D c p) :
    DetThruDone M sem D c p :=
  DeterministicThroughProofs.DetThruDone.of_single hw he hs hi hm h0 hc det

/-- (T6) Historical replay below a single deterministic witness. -/
theorem DetThru.of_single (hc : Supports (↑D : Set A) c) (det : DetR M sem D c p) :
    DetThru M sem D c p :=
  DeterministicThroughProofs.DetThru.of_single hw he hs hi hm h0 hc det

end SSA.Pool

namespace SSA.SC.Pool.DetThru
export _root_.SSA.Pool.DetThru (of_single)
end SSA.SC.Pool.DetThru

namespace SSA.SC.Pool.DetThruDone
export _root_.SSA.Pool.DetThruDone (of_single)
end SSA.SC.Pool.DetThruDone
