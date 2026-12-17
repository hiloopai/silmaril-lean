module

public import Silmaril.Proofs.SSA.HavocResponse.Comparison
public import Silmaril.Proofs.SSA.HavocResponse.Typing

/-! # A valid, underivable instance of havoc-past for every infinite name type -/

public section

namespace SSA.HavocResponse.Free.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Q" => footprint 𝔸
local notation "sp" => Specs.sp (specs 𝔸) SEOp.free

theorem separated : ¬ PoolEqAt (interpret (program 𝔸 .both)) (interpret (program 𝔸 .after)) (entry 𝔸) := by
  let x := Classical.arbitrary 𝔸
  obtain ⟨y, hy⟩ := Finset.exists_notMem ({x} : Finset 𝔸)
  obtain ⟨l, hl⟩ := Finset.exists_notMem ({x, y} : Finset 𝔸)
  have ne : x ≠ y := Ne.symm (by simpa using hy)
  have separate : l ≠ x ∧ l ≠ y := by simpa using hl
  have eq := selected_eq ne separate.1 separate.2
  apply separation (a := address) (precise (args x y l)) (row_mem ne l (.num 1))
  · simpa [address, args, Std.val_var_z, twoCells] using hl
  · rw [eq]
    exact Set.singleton_nonempty _
  · rw [eq]
    simp [address, args, Std.val_var_z, triple]

theorem not_derivable (b : Bool) :
    ¬ D (.eqReg b (target 𝔸) (program 𝔸 .both) (program 𝔸 .after) (entry 𝔸)) :=
  fun h => separated 𝔸 (HavocResponse.region h).2.2

theorem not_universal (b : Bool) :
    ¬ ∀ (F : CAssn (thr 𝔸) ctx) (k : sig.LTy) (L : LTyR (thr 𝔸).parts ctx k)
      (r : CTm (thr 𝔸) (.unit :: ctx) k .reg) (ε : Fx),
      D (.reg .part L.wk r (input (Q).wk ((sp).postAt address .unit) F.wk) ε) →
      D (.eqReg b L (Placement.both.region Q .free address r) (Placement.after.region Q .free address r)
        (input Q ((sp).preAt address .unit) F)) := by
  intro h
  apply not_derivable 𝔸 b
  exact (response_iff (f := .free) (v := address) (e := .unit)
    (p := .both) (t := .after) precise (entails_refl _)).mpr h

end SSA.HavocResponse.Free.Proofs
