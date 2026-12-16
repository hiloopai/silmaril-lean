module

public import Silmaril.SSA.MixedSCBounds.Pool.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.Match

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.RAV SSA.Nom Silmaril.SSA.MixedSCBounds

variable {𝔸 X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S (Heap 𝔸)} {N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)}
  {c : St 𝔸 S X × Views 𝔸} {m : Mem 𝔸} {h : Heap 𝔸} {B : Finset 𝔸} {x : X}

/-- Lift an SC exit along the lower simulation while maintaining
an RA invariant. Both runs realize the same fresh representative,
including the final heap. No equivariance of the invariant is needed. -/
theorem matched_exit {Y : Type*} (low : Below M N) (he : M.Equivariant)
    (Inv : St 𝔸 S X × Views 𝔸 → Mem 𝔸 → Y → Prop) (avoid : Y → Finset 𝔸)
    (safe : ∀ s w y, Inv s w y → ¬ RPoolFault N s w)
    (advance : ∀ s w y K t z, Inv s w y → RPoolStep N s w K t z → Disjoint K (avoid y) →
      ∃ y', Inv t z y')
    {y : Y} (hi : Inv c m y) (hx : M.PoolExits c.1 (erase m) B x h) (F : Finset 𝔸) :
    ∃ C u z d y', Inv d z y' ∧ d.1.Done u ∧ Disjoint C F ∧
      M.PoolExits c.1 (erase m) C u (erase z) ∧ RPoolExitsV N c m C u (d.2.view Thr.main) z ∧
      Res.mk B (x, h) = Res.mk C (u, erase z) :=
  Proofs.SSA.AtomicStageAdequacy.matched_exit low he Inv avoid safe advance hi hx F

end Silmaril.SSA.AtomicStageAdequacy
