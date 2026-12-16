module

import Silmaril.SSA.HavocDerivations.Thms

/-! Public client of the pinned §4.8 derivations in Neel Krishnaswami's SSA. -/

namespace SSA.HavocDerivations.Client

open Ref SSA.Std ContextsComparison
open scoped ProdAlg

local notation "T" => thr ℕ
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

open FreeGuard in
example (b : Bool) :
    ¬ D (.eqReg b target havocFirst freeFirst FreeGuard.input) ∧
      D (.eqReg b target (CTm.havoc footprint freeFirst) freeFirst FreeGuard.input) :=
  ⟨not_pinned b, HavocDerivations.repeated b⟩

open FreeGuard in
example : PoolEqAt (CTm.havoc footprint freeFirst) freeFirst FreeGuard.input :=
  (ActionRules.region (ActionRules.of_pinned (HavocDerivations.repeated false))).2.2

-- Return the value read. The remainder may contain arbitrary concurrent resources.
variable {Γ : Ctx sig} {Q : Assn (model ℕ) Γ} (l : Tm sig .pure Γ (.base .loc))
  (w : Tm sig .pure Γ (.base .val)) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)

include hd in
example (b : Bool) :
    let ret : CTm T (.base .val :: Γ) (.arr (.base .val)) .reg := .app .stoup (.var .z)
    let L : LTyR (thr ℕ).parts Γ (.arr (.base .val)) := .arr _ .top Fx.one
    let pre := (liftA T (Q.star (pt l w))).star .top
    let s := CTm.op SEOp.read l (CTm.havoc Q.wk ret)
    D (.eqReg b L (CTm.havoc Q (.op SEOp.read l ret)) s pre) ∧
      D (.eqReg b L (CTm.havoc Q s) s pre) := by
  dsimp only
  rw [← input_eq]
  constructor
  · exact read_commute hd (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))
  · exact read_past hd (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))

end SSA.HavocDerivations.Client
