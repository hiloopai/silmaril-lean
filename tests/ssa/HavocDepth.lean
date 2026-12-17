module

public import Silmaril.SSA.RestrictiveExits.HavocDepth.Thms
public import Silmaril.SSA.HavocAllocation.Models.Thms

/-! Named clients on Neel Krishnaswami's original standard heap.
The reset can restore a linked chain of any positive length. -/

public section

namespace SSA.HavocDepth.Client

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

local notation "Loc" => Ty.base SBase.loc
local notation "Chains" => chains (𝔸 := ℕ)
local notation "zeroValue" => numT 0
local notation "L" => resultType Chains SEOp.alloc zeroValue Tm.unit
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)
local notation "run" => fun p : Placement => p.region Chains SEOp.alloc zeroValue (response Loc)
local notation "start" => fun n => liftA (thr ℕ) (upToSize Chains n)

theorem typed (p : Placement) (n : ℕ) : D (.reg .part L (run p) (start n) Fx.none) := by
  have t := HavocDerivations.typed (f := SEOp.alloc) (v := zeroValue) (e := .unit) p chains_determinate
    (HavocAllocation.response_typed (Q := Chains) (w := zeroValue))
  rw [input, alloc_preAt, liftA_emp, emp_star, star_emp] at t
  exact .conseq .part t (liftA_mono (upToSize_le Chains n))

/-- Outer derivation for every fixed finite bound and both placements. -/
theorem outer (p : Placement) (n : ℕ) : D (.eqReg true L (run p) (run .after) (start n)) := by
  have e := alloc_cover p n chains_determinate (HavocAllocation.response_typed (Q := Chains) (w := zeroValue))
  rwa [star_emp] at e

/-- Zero is a vacuous input here. One is inhabited and two separates the flags. -/
theorem inner (p : Placement) (ne : p ≠ .after) (n : ℕ) :
    D (.eqReg false L (run p) (run .after) (start n)) ↔ n ≤ 1 := by
  rw [HavocDepth.response_iff ne chains_determinate (upToSize_le Chains n)]
  constructor
  · intro small
    by_contra! big
    obtain ⟨u, hu, size⟩ := chains_size (𝔸 := ℕ) ((), 0) 1
    have h := small ((), 0) u ⟨hu, by omega⟩
    omega
  · exact fun hn _ _ hu => hu.2.trans hn

theorem no_inner_past : ¬ D (.eqReg false L (run .both) (run .after) (start 2)) := by
  rw [inner .both (by intro h; cases h)]
  decide

theorem no_inner_exchange : ¬ D (.eqReg false L (run .before) (run .after) (start 2)) := by
  rw [inner .before (by intro h; cases h)]
  decide

/-- Open-pool agreement still holds without an entry bound. -/
theorem agreement (p : Placement) : CEqReg (poolEq ℕ) L (run p) (run .after) (liftA (thr ℕ) Chains) := by
  have e := HavocAllocation.all_outer (poolEq ℕ) OuterSoundness.sat_standard p chains_determinate
    (HavocAllocation.response_typed (Q := Chains) (w := zeroValue))
  rwa [star_emp] at e

/-- Expanding allocation and hoisting the binder does not permit absorption. -/
theorem no_private_past :
    ¬ D (.eqReg false L (.new (HavocAllocation.body .both Chains zeroValue (response Loc)))
      (.new (HavocAllocation.body .after Chains zeroValue (response Loc))) (liftA (thr ℕ) Chains)) := by
  rw [private_iff (by intro h; cases h) chains_determinate]
  intro small
  obtain ⟨u, hu, size⟩ := chains_size (𝔸 := ℕ) ((), 0) 1
  have h := small _ u hu
  omega

/-- Thread tokens, obligations and the rest of the heap need no size bound. -/
theorem framed_past {F R : CAssn (thr ℕ) [Loc]} {k : sig.LTy} {K : LTyR (thr ℕ).parts [Loc] k}
    {t : CTm (thr ℕ) [Loc, Loc] k .reg} {ε : Fx} (small : R.Entails ((start 1).star F))
    (ht : D (.reg .part K.wk t (input (Chains).wk (pt (.var .z) zeroValue) F.wk) ε)) :
    D (.eqReg false K (Placement.both.region Chains SEOp.alloc zeroValue t)
      (Placement.after.region Chains SEOp.alloc zeroValue t) R) := by
  have guard : R.Entails ((liftA (thr ℕ) Chains).star F) :=
    fun γ _ h => star_mono (liftA_mono (upToSize_le Chains 1)) (entails_refl F) γ (small γ h)
  apply (suffix_iff (p := .both) (by intro h; cases h) chains_determinate guard).mpr small k K t ε
  rwa [alloc_postAt_num]

end SSA.HavocDepth.Client
