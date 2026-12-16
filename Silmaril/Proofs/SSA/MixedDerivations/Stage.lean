module

public import Silmaril.SSA.MixedDerivations.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms


public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
/-! Specialization to Neel Krishnaswami's atomic stage in ssa-v2,
revision 899e2461. The machines coincide at the standard sorts.
The observation policy can be used at any sorts. -/

open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F L X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  [Nominal 𝔸 L] [Nominal 𝔸 X]

variable (sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L) (app : F → Val 𝔸 → L)

theorem family_eq : atFamG (SSA.Ref.TyDen (Std.base 𝔸)) sem app = Atomic.atFamW sem app := by
  funext k
  cases k <;> rfl

private theorem world_heq {B C : XFam 𝔸 (Atomic.gsigW 𝔸 F) (Atomic.CMem 𝔸 F) L}
    (x : WExt (Atomic.besideW 𝔸 F) B) (y : WExt (Atomic.besideW 𝔸 F) C)
    (h : B = C) (hi : x.Inv = y.Inv) : HEq x y := by
  cases h
  cases x; cases y; cases hi
  rfl

theorem good_eq (Q : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L X) (Z : RPostS 𝔸 (Atomic.CMem 𝔸 F) L) :
    AGoodG (SSA.Ref.TyDen (Std.base 𝔸)) sem app Q Z = Atomic.AGoodW sem app Q Z := by
  unfold AGoodG Atomic.AGoodW
  congr 1
  · exact family_eq sem app
  · exact world_heq _ _ (family_eq sem app) rfl

end Silmaril.Proofs.SSA.MixedDerivations
