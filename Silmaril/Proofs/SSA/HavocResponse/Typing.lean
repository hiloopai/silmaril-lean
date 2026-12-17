module

public import Silmaril.Proofs.SSA.HavocResponse.Footprint
public import Silmaril.SSA.HavocDerivations.Response.Thms
public import Silmaril.SSA.ContextsComparison.Motion.Thms
public import Silmaril.SSA.OuterSoundness.Sound

/-! # Source typings and standard semantic equalities for the free response -/

public section

namespace SSA.HavocResponse.Free.Proofs

open Nom Ref SepAlg SSA.Std HavocDerivations
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Q" => footprint 𝔸
local notation "T" => thr 𝔸

theorem typed (p : Placement) : D (.reg .part (target 𝔸) (program 𝔸 p) (entry 𝔸) Fx.none) := by
  let F : CAssn T ctx := .emp
  have hr : D (.reg .part (target 𝔸).wk (response .unit)
      (input (Q).wk (((specs 𝔸).sp SEOp.free).postAt address .unit) F.wk) Fx.none) := by
    rw [input_eq, show F.wk (A := .unit) = .emp from rfl, star_emp]
    exact SSA.Std.CDer.exit .part (.var .z) (Fx.le_refl _) (fun _ _ h => h)
  have h := HavocDerivations.typed (L := target 𝔸) (F := F) (f := .free) (v := address)
    (e := .unit) p precise hr
  rwa [input_eq, star_emp] at h

theorem standard :
    TEqAt (target 𝔸) (program 𝔸 .both) (program 𝔸 .after) (entry 𝔸) ∧
      PoolEqAt (program 𝔸 .both) (program 𝔸 .after) (entry 𝔸) := by
  have pre : (entry 𝔸).Entails ((entry 𝔸).star .top) := fun _ _ hp => ⟨_, _, hp, trivial, join_emp _⟩
  exact ContextsComparison.Motion.standard_past (f := .free) (v := address) .unit precise pre
    (response .unit) (OuterSoundness.standard (typed 𝔸 .both)).1 (OuterSoundness.standard (typed 𝔸 .after)).1

end SSA.HavocResponse.Free.Proofs
