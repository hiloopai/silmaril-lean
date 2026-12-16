module

public import Silmaril.SSA.HavocDerivations.Free.Thms
public import Silmaril.SSA.ContextsComparison.FreeGuard.Thms

/-! # A pinned derivation on the separating input of FreeGuard -/

public section

namespace SSA.HavocDerivations.Proofs

open Ref SSA.Std ContextsComparison
open scoped ProdAlg

local notation "T" => thr ℕ
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

open FreeGuard in
/-- The same input and exit that refute exchange admit absorption
in the original signature, with either equation flag. -/
theorem repeated (b : Bool) :
    D (.eqReg b target (CTm.havoc footprint freeFirst) freeFirst FreeGuard.input) := by
  have cell : footprint.Entails (ptAny (.var (.s .z))) := by
    rw [← ptAny_wk]
    exact fun _ _ h => ⟨_, h⟩
  have h : D (.reg .part target.wk suffix ((liftA T footprint.wk).star .emp) Fx.one) := by
    rw [star_emp]
    exact SSA.Std.CDer.exit .part .unit (Fx.le_refl _) (fun _ _ h => h)
  have e := free_past (b := b) (l := address) (F := .emp) cell h
  rw [HavocDerivations.input, star_emp] at e
  exact e

end SSA.HavocDerivations.Proofs
