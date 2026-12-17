module

public import Silmaril.SSA.RunEffects.Heap.Defs
public import Silmaril.SSA.RunEffects.Acquire.Thms
public import Silmaril.SSA.RunEffects.Stoup.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
import Silmaril.Proofs.SSA.RunEffects.Heap

/-! Silmaril proofs for the heap lock of Neel Krishnaswami's standard model.
The initial part generalizes his `n1Pre_sat` at a half share. -/

public noncomputable section

namespace SSA.RunEffects.Example

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open Nom SepAlg
open SSA.Std (SBase sigD16 half_pos' half_le_one)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

variable (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1)

/-- The example has a concrete admitted input for every valuation. -/
theorem before_mem (γ : (model A).env context) :
    (cellAt x hx hx' false (.var .z) lockR.wk γ, Obs.obs 1 ∅) ∈ (before x hx hx').sat γ :=
  Proofs.before_mem x hx hx' γ

/-- Acquiring any legal fraction meets the resource post on runs. -/
theorem typed : Reg .part (after (A := A) x hx hx') takeLock (before x hx hx') (acquireFx x) :=
  Proofs.typed x hx hx'

theorem whole : Reg .part (after (A := A) 1 one_pos (le_refl 1)) takeLock
    (before 1 one_pos (le_refl 1)) Fx.nbOnly :=
  (typed 1 one_pos (le_refl 1)).subEff ⟨False.elim, False.elim, fun _ => rfl⟩

/-- At any proper share, typing holds precisely when the effect advertises no predicate. -/
theorem share_iff (lt : x < 1) (δ : Fx) :
    Reg .part (after (A := A) x hx hx') takeLock (before x hx hx') δ ↔ ∀ π, ¬ δ.has π :=
  ⟨fun h _ tag => Proofs.share_no_tag x hx hx' lt tag h.2,
    fun h => ⟨(typed x hx hx').1, fun π tag => (h π tag).elim⟩⟩

/-- Exact threshold for nonblocking for this program. -/
theorem nb_iff :
    Reg .part (after (A := A) x hx hx') takeLock (before x hx hx') Fx.nbOnly ↔ x = 1 :=
  ⟨fun h => (lt_or_eq_of_le hx').resolve_left (fun lt => (share_iff x hx hx' lt _).mp h .nb trivial),
    fun eq => (typed x hx hx').subEff ⟨False.elim, False.elim, fun _ => eq⟩⟩

theorem half_iff (δ : Fx) :
    Reg .part (after (A := A) (1/2) half_pos' half_le_one) takeLock
      (before (1/2) half_pos' half_le_one) δ ↔ ∀ π, ¬ δ.has π :=
  share_iff (1/2) half_pos' half_le_one (by norm_num) δ

theorem half_no_tag {δ : Fx} {π : Pred} (tag : δ.has π) :
    ¬ EffReg (after (A := A) (1/2) half_pos' half_le_one) takeLock
      (before (1/2) half_pos' half_le_one) δ :=
  Proofs.share_no_tag (1/2) half_pos' half_le_one (by norm_num) tag

end SSA.RunEffects.Example
