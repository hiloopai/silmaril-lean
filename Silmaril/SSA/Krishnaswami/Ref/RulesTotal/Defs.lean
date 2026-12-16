module

public import Silmaril.SSA.Krishnaswami.Ref.Ren.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/RulesTotal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rules of the total mode (note 3.10; theory 3.9, 5.2 (c))

* `LTyR.lower`: `∃m : O. M[m/n] ∧ m ≺ n`.
* `ValidLab.fixTotal`: fix↓.
* `Assn.Avail`, `Assn.Room`, `Assn.AvailNu`: the readings of `avail`, `room` and `availν`
  (theory 5.1), the last for one name.
* `ValidReg.inhaleTotal`, `ValidReg.refillTotal`, `ValidReg.newInhaleTotal`: inhale↓, refill↓,
  and new-inhale↓ for one name.  These use (W2).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

namespace LTyR

/-- `∃m : O. M[m/n] ∧ m ≺ n`, for the newest variable `n` and a pure relation `≺`. -/
def lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    {k : S.LTy} → LTyR I (O :: Γ) k → LTyR I (O :: Γ) k
  | _, .arr A P φ => .arr A
      ⟨fun δ => {w | ∃ m, ρ m δ.1.2 ∧ w ∈ P.sat ((δ.1.1, m), δ.2)}, fun π δ w ⟨m, hm, hw⟩ =>
        ⟨π • m, hρ π _ _ hm, P.smul_mem π ((δ.1.1, m), δ.2) w hw⟩⟩ φ
  | _, .prod L M => .prod (L.lower ρ hρ) (M.lower ρ hρ)
  | _, .top => .top

end LTyR

/-! ### The readings of the side conditions (theory 5.1) -/

namespace Assn

/-- `avail(y : A. P)`: beside every state there is room for a state satisfying `P`, for some
`y`. -/
def Avail {A : S.Ty} (P : Assn I (A :: Γ)) : Prop :=
  ∀ (γ : I.env Γ) (w : W), ∃ (a : I.ty A) (p : W), p ∈ P.sat (γ, a) ∧ ∃ wp, Join w p wp

/-- `room(P, y : A. Q)`: where a state satisfying `P` was, there is room for one satisfying
`Q`. -/
def Room {A : S.Ty} (P : Assn I Γ) (Q : Assn I (A :: Γ)) : Prop :=
  ∀ (γ : I.env Γ) (p : W), p ∈ P.sat γ → ∀ g x : W, Join g p x →
    ∃ (a : I.ty A) (q : W), q ∈ Q.sat (γ, a) ∧ ∃ y, Join g q y

/-- `availν(x. y : A. P)`, for one name `x`. -/
def AvailNu {A : S.Ty} (P : Assn I (A :: .base I.loc :: Γ)) : Prop :=
  ∀ (γ : I.env Γ) (w : W) (l : 𝔸), l ∉ supp (𝔸 := 𝔸) γ → l ∉ supp (𝔸 := 𝔸) w →
    ∃ (a : I.ty A) (p : W),
      p ∈ P.sat (((γ, I.ofName l), a) : I.env (A :: .base I.loc :: Γ)) ∧ ∃ wp, Join w p wp

end Assn

end Ref

end SSA
