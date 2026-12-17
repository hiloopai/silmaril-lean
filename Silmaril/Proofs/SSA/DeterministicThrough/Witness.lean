module

public import Silmaril.SSA.DeterministicThrough.Base.Thms
public import Silmaril.SSA.DeterministicThrough.Order.Thms
public import Silmaril.SSA.DeterministicThrough.Reservation.Thms
import Silmaril.SSA.RunEffects.Reservation.Thms

/-! Neel Krishnaswami's §7.14 (T6) for single-witness determinacy. -/

public section

universe u

namespace SSA.Pool.DeterministicThroughProofs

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
    DetThruDone M sem D c p := by
  have nb : NbR M sem (fun _ => ∅) D c p := RunEffects.Reserved.DetR.nb hw he h0 hs hc det
  obtain ⟨s, b, hb, hd, le⟩ := det
  have acts := Machine.Acts.mono (fun a _ => hm a) (Machine.acts_true b)
  have base := DetThruDone.thrF hw he hs hi acts h0 hb hd (p := p)
  exact DetThruDone.forget hw he hs hc
    (DetThruDone.of_le hw he hs le (nb.mono Finset.subset_union_left) base)

/-- (T6) Historical replay below a single deterministic witness. -/
theorem DetThru.of_single (hc : Supports (↑D : Set A) c) (det : DetR M sem D c p) :
    DetThru M sem D c p :=
  (DetThruDone.of_single hw he hs hi hm h0 hc det).thru

end SSA.Pool.DeterministicThroughProofs
