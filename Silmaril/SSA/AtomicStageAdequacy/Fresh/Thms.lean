module

public import Silmaril.SSA.AtomicStageAdequacy.Views.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.Fresh

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.RAV SSA.Nom

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) W} {c : St 𝔸 S X × Views 𝔸} {m n : W} {B : Finset 𝔸}
  {x : X} {V : RA.View 𝔸}

/-- Replay a nominal exit while preserving a local invariant.
Name avoidance may depend on the current witness. The resulting
representative is itself a run from the original input. -/
theorem fresh_exit {Y : Type*} (he : N.Equivariant)
    (Inv : St 𝔸 S X × Views 𝔸 → W → Y → Prop) (avoid : Y → Finset 𝔸)
    (advance : ∀ s w y K t z, Inv s w y → RPoolStep N s w K t z → Disjoint K (avoid y) →
      ∃ y', Inv t z y')
    {y : Y} (hi : Inv c m y) (hx : RPoolExitsV N c m B x V n) (F : Finset 𝔸) :
    ∃ C u z d y', Inv d z y' ∧ d.1.Done u ∧ Disjoint C F ∧
      RPoolExitsV N c m C u (d.2.view Thr.main) z ∧
      Res.mk B (x, V, n) = Res.mk C (u, d.2.view Thr.main, z) :=
  Proofs.SSA.AtomicStageAdequacy.fresh_exit he Inv avoid advance hi hx F

end Silmaril.SSA.AtomicStageAdequacy
