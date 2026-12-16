module

public import Silmaril.SSA.SSASharing.Examples.Defs
import Silmaril.Proofs.SSA.SSASharing.Examples

/-! # A case sequence and a mutually recursive two-entry loop -/

public section

namespace SSA.Sharing.Examples

open SSA.Ord

variable {S : Sig} {Γ Δ K : Ctx S}

theorem cascade_size (x : Var Γ (.sum .unit .unit)) (n : Nat) :
    tmSize (cascade x n) = 5 * n + 1 ∧ bindCost (cascade x n) = 14 * n + 2 :=
  Proofs.cascade_size x n

theorem shared_size (x : Var Γ (.sum .unit .unit)) (n : Nat) (ρ : Ren Γ Δ)
    (r : ARgn S (.unit :: Δ) K) :
    rgnSize (bind (cascade x n) ρ r).rgn = 14 * n + 2 + rgnSize r.rgn := by
  rw [bind_size, (cascade_size x n).2]

theorem copied_size (x : Var Γ (.sum .unit .unit)) (n : Nat) (ρ : Ren Γ Δ)
    (r : ARgn S (.unit :: Δ) K) :
    rgnSize (ANFren (cascade x n) ρ r).rgn + 8 = 2 ^ n * (10 + rgnSize r.rgn) :=
  Proofs.copied_size x n ρ r

theorem loop_size (S : Sig) :
    rgnSize (link (M := entries S) (back (loop S)) (caller S)).rgn = 88 :=
  Proofs.loop_size S

theorem loop_eqv (S : Sig) :
    Rgn.Eqv (link (M := entries S) (back (loop S)) (caller S)).rgn
      (Rgn.sletWh (leaves (entries S)) (loop S).fam (caller S).rgn) :=
  link_eqv (loop S) (caller S)

/-- The impossible jump at an empty interface still has code and is counted. -/
theorem empty_route_size : rgnSize (route (Γ := Γ) .top (Ren.id [])).rgn = 6 := rfl

end SSA.Sharing.Examples
