module

public import Silmaril.SSA.AtomicStageAdequacy.Pool.Thms
public import Silmaril.SSA.MixedSCBounds.World.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.SC

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSCBounds
open scoped Pointwise

variable {𝔸 X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S (Heap 𝔸)} {N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)} {σ : St 𝔸 S X}
  {P : Set (Heap 𝔸)} {R : Set (X × RA.View 𝔸 × Mem 𝔸)} {Q : Set (X × Heap 𝔸)}

/-- Transfer a partial pool triple to the actual SC scheduler.
Only the lower bound on steps is used. Every compatible SC heap
frame can be represented by an RA memory. -/
theorem triple_below (low : Below M N) (he : M.Equivariant)
    (ht : RPoolTripleV N σ ((over 𝔸).upPre P) R)
    (hs : ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) Q)
    (hq : ∀ x V p, (x, V, p) ∈ R → (x, erase p) ∈ Q) :
    M.withSched.Triple (run σ) P Q :=
  Proofs.SSA.AtomicStageAdequacy.triple_below low he ht hs hq

/-- At the mixed atomic stage, a stale CAS failure in RA does not
invalidate this direction. No chain or freshness hypothesis on CAS. -/
theorem sc_triple {Fam : Type} [Nominal 𝔸 Fam] {s : St 𝔸 (Atomic.gsigW 𝔸 Fam) X}
    (ht : RPoolTripleV (Atomic.machW 𝔸 Fam) s ((over 𝔸).upPre P) R)
    (hs : ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) Q)
    (hq : ∀ x V p, (x, V, p) ∈ R → (x, erase p) ∈ Q) :
    (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).withSched.Triple (run s) P Q :=
  triple_below (sc_below Fam _) (sc_equivariant Fam _) ht hs hq

end Silmaril.SSA.AtomicStageAdequacy
