module

public import Silmaril.SSA.ResumptionModel.Closure.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Closure

/-! Bounding even the totalized operations lets us restrict the original monad directly. -/

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L X Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X] [Nominal 𝔸 Y] {K : Type*} [Infinite K]

variable {E : Seg.NEnv 𝔸 P L}

theorem within_ret (h : WaitBound K E) (x : X) : Within K E ((Seg.segN 𝔸 E).ret x) :=
  Proofs.within_ret h x

/-- The unit fits the bound exactly when waiting does. -/
theorem waitBound_iff_ret : WaitBound K E ↔
    ∀ (X : Type u) [Nominal 𝔸 X] (x : X), Within K E ((Seg.segN 𝔸 E).ret x) :=
  Proofs.waitBound_iff_ret

theorem within_bind (h : WaitBound K E) {s : (Seg.segN 𝔸 E).T X} {f : X → (Seg.segN 𝔸 E).T Y}
    (hs : Within K E s) (hf : ∀ x, Within K E (f x)) : Within K E ((Seg.segN 𝔸 E).bind s f) :=
  Proofs.within_bind h hs hf

theorem within_dagger (h : WaitBound K E) {f : X → (Seg.segN 𝔸 E).T (Y ⊕ X)}
    (hf : ∀ x, Within K E (f x)) (x : X) : Within K E ((Seg.segN 𝔸 E).dagger f x) :=
  Proofs.within_dagger h hf x

end Silmaril.SSA.ResumptionModel
