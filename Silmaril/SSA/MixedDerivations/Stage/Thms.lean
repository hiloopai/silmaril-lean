module

public import Silmaril.SSA.MixedDerivations.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Stage

/-! Specialization to Neel Krishnaswami's atomic stage in ssa-v2,
revision 899e2461. The machines coincide at the standard sorts.
The observation policy can be used at any sorts. -/

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F L X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  [Nominal 𝔸 L] [Nominal 𝔸 X]

theorem noCell_iff (P : Fam 𝔸 X (State 𝔸 F)) : Atomic.NoCell P ↔ NoCell P :=
  ⟨fun h b a c => h b (a, c), fun h b p => h b p.1 p.2⟩

theorem observations_of_noCell {S : Sig} {I : SSA.Guarded.Ref.Interpretation 𝔸 S (State 𝔸 F)}
    (h : ∀ A P, I.Observable A P → Atomic.NoCell P) : Observations I :=
  fun A P hp _ => noCell_visible ((noCell_iff P).mp (h A P hp))

theorem pool_eq : pool 𝔸 F (SSA.Ref.TyDen (Std.base 𝔸)) = Atomic.machW 𝔸 F := rfl

theorem parts_eq : parts 𝔸 F (SSA.Ref.TyDen (Std.base 𝔸)) = Atomic.machWC 𝔸 F := rfl

variable (sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L) (app : F → Val 𝔸 → L)

theorem family_eq : atFamG (SSA.Ref.TyDen (Std.base 𝔸)) sem app = Atomic.atFamW sem app :=
  Proofs.SSA.MixedDerivations.family_eq sem app

theorem safe_eq : ASafeG (X := X) (SSA.Ref.TyDen (Std.base 𝔸)) sem app = Atomic.ASafeW sem app := by
  unfold ASafeG Atomic.ASafeW
  rw [family_eq, parts_eq]

theorem good_eq (Q : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L X) (Z : RPostS 𝔸 (Atomic.CMem 𝔸 F) L) :
    AGoodG (SSA.Ref.TyDen (Std.base 𝔸)) sem app Q Z = Atomic.AGoodW sem app Q Z :=
  Proofs.SSA.MixedDerivations.good_eq sem app Q Z

end Silmaril.SSA.MixedDerivations
