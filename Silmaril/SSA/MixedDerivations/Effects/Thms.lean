module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EffAlg.Thms
import Silmaril.SSA.Krishnaswami9BA.Std.Eff.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Effects

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.Guarded.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Interpretation 𝔸 S W} (T : ThrModel I)

/-- Krishnaswami's effect algebra allows a constant classification
of instructions with any nonblocking grade. The syntax alone cannot
enforce that its read-only annotation is accurate. -/
theorem constant_grade (g : Fx) (hg : g.has .nb) :
    ∃ E : CEffAlg T, ∀ {Γ : Ctx S} k (v : Tm S .pure Γ (S.esrc k)) π,
      E.pred π (E.act k v) ↔ g.has π :=
  Proofs.SSA.MixedDerivations.constant_grade T g hg

theorem effects_exist : Nonempty (CEffAlg T) := by
  obtain ⟨E, _⟩ := constant_grade T Fx.nbOnly trivial
  exact ⟨E⟩

end Silmaril.SSA.MixedDerivations
