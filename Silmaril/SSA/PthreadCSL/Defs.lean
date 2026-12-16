module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Rules
public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms

/-!
# Fractional mutex permissions for Neel Krishnaswami's concurrent λ_lab

These predicates use the tokens and formula identity of *ssa-v2*.
The protected assertion is first when held, ready for a framed heap operation.
-/

@[expose] public section

namespace Silmaril.SSA.PthreadCSL

open _root_.SSA _root_.SSA.Ref
open scoped ProdAlg

structure Share where
  amount : ℚ
  pos : 0 < amount
  bound : amount ≤ 1

def whole : Share := ⟨1, one_pos, le_refl 1⟩
def half : Share := ⟨1 / 2, Std.half_pos', Std.half_le_one⟩

theorem two_halves : whole.amount = half.amount + half.amount := by norm_num [whole, half]

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- A share keeps the name live. It does not assert that the mutex is free. -/
def permit (x : Share) (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) : CAssn T Γ :=
  lockA x.amount x.pos x.bound v R

def outside (x : Share) (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ)
    (m : WithTop ℕ) (O : Finset ℕ) (F : CAssn T Γ) : CAssn T Γ :=
  ((obsA T Γ m O).star (permit x v R)).star F

/-- The part retained across an operation on the payload. O is the lockset before entry. -/
def guard (x : Share) (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ)
    (m : WithTop ℕ) (O : Finset ℕ) (F : CAssn T Γ) : CAssn T Γ :=
  ((obsA T Γ m (insert R.lv O)).star (heldA x.amount x.pos x.bound v R)).star F

def inside (x : Share) (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ)
    (m : WithTop ℕ) (O : Finset ℕ) (F : CAssn T Γ) : CAssn T Γ :=
  R.assn.star (guard x v R m O F)

end

end Silmaril.SSA.PthreadCSL
