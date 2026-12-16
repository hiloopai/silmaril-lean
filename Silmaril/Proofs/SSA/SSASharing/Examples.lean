module

public import Silmaril.SSA.SSASharing.Examples.Defs
public import Silmaril.Proofs.SSA.SSASharing.Size

/-! Size of the copying and sharing translations on the same case sequence. -/

public section

namespace SSA.Sharing.Examples.Proofs

open SSA.Ord

variable {S : Sig} {Γ Δ K : Ctx S}

theorem cascade_size (x : Var Γ (.sum .unit .unit)) (n : Nat) :
    tmSize (cascade x n) = 5 * n + 1 ∧ bindCost (cascade x n) = 14 * n + 2 := by
  induction n generalizing Γ with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h, g⟩ := ih (Var.s (B := .unit) x)
    simp only [cascade, choose, tmSize, bindCost, h, g]
    omega

private theorem choose_size (x : Var Γ (.sum .unit .unit)) (ρ : Ren Γ Δ)
    (r : ARgn S (.unit :: Δ) K) :
    rgnSize (ANFren (choose x) ρ r).rgn = 8 + 2 * rgnSize r.rgn := by
  simp only [choose, ANFren, ARgn.rgn, rgnSize, Val.tm, tmSize,
    ARgn.rgn_ren, Sharing.Proofs.rgnSize_ren]
  omega

theorem copied_size (x : Var Γ (.sum .unit .unit)) (n : Nat) (ρ : Ren Γ Δ)
    (r : ARgn S (.unit :: Δ) K) :
    rgnSize (ANFren (cascade x n) ρ r).rgn + 8 = 2 ^ n * (10 + rgnSize r.rgn) := by
  induction n generalizing Γ Δ with
  | zero =>
    simp only [cascade, ANFren, ARgn.rgn, rgnSize, Val.tm, tmSize, pow_zero, Nat.one_mul]
    omega
  | succ n ih =>
    simp only [cascade, ANFren, choose_size, pow_succ', Nat.mul_assoc]
    have h := ih (Var.s (B := .unit) x) ρ.lift (r.ren Ren.wk.lift)
    rw [ARgn.rgn_ren, Sharing.Proofs.rgnSize_ren] at h
    omega

private theorem cost_ren {ε : Eff} {A : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    bindCost (a.ren ρ) = bindCost a := by
  induction a generalizing Δ <;> simp only [bindCost, Tm.ren, *]

theorem loop_size (S : Sig) :
    rgnSize (link (M := entries S) (back (loop S)) (caller S)).rgn = 88 := by
  rw [link_size, back, bindId, bind_size]
  simp only [loop, lower, Tm.wk₁, cost_ren, bindCost, Tm.up, route, entries, forks, caller,
    ARgn.rgn, rgnSize, Val.tm, tmSize]

end SSA.Sharing.Examples.Proofs
