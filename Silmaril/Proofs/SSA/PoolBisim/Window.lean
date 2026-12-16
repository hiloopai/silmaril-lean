module

public import Silmaril.Proofs.SSA.PoolBisim.Core

/-!
# The system of one focused segment beside the remaining pool

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}

variable (M sem E F K) (t : 𝔸)

def By (x y : RPos S E) (s : 𝔸) : Prop :=
  ∃ A, Fits sem x.2.1 (E.part x.2.2.1) ∧ Disjoint A x.1 ∧
    Turn M sem E F K x.2.1 x.2.2.1 x.2.2.2 s A y.2.1 y.2.2.2 ∧
    y.2.2.1 = x.2.2.1 ∧ y.1 = x.1 ∪ A

def window : Sys3 (RPos S E) where
  a x y := By M sem E F K x y t ∧ ¬ x.2.1.AtEnd t
  b x y := ∃ s, s ≠ t ∧ By M sem E F K x y s
  m := (rigid M sem E F K).move
  bot₁ x := ∃ p, x.2.1.pool.val t = some (⊥, p)
  bot₂ x := ∃ s p, s ≠ t ∧ x.2.1.pool.val s = some (⊥, p)

abbrev small := (window M sem E F K t).apart fun x => F x.2.2.1

/-- The passive pool has an empty machine part at the focused thread. -/
structure Desk (S : ActSig.{u}) (E : Pool.Env 𝔸 W Fml X) where
  pool : Cfg 𝔸 S W Fml X
  state : E.Q
  budget : Nat
  whole : Part 𝔸 W Fml

instance : MulAction (FinPerm 𝔸) (Desk S E) where
  smul π x := ⟨π • x.pool, π • x.state, x.budget, π • x.whole⟩
  one_smul x := by
    change Desk.mk (1 • x.pool) (1 • x.state) x.budget (1 • x.whole) = x
    rw [one_smul, one_smul, one_smul]
  mul_smul π ρ x := by
    change Desk.mk ((π * ρ) • x.pool) ((π * ρ) • x.state) x.budget ((π * ρ) • x.whole) = _
    rw [mul_smul, mul_smul, mul_smul]
    rfl

def side : SSA.Env 𝔸 W where
  Q := Desk S E
  frame x := x.whole.1
  move x A a y :=
    FitsAt sem x.pool (E.part x.state) x.whole ∧ FitsAt sem y.pool (E.part y.state) y.whole ∧
    ((∃ s, s ≠ t ∧ Turn M sem E F K x.pool x.state x.budget s A y.pool y.budget ∧
      y.state = x.state ∧ (a = true → F x.state)) ∨
    ∃ N l, E.move x.state A N l a y.state ∧ Move sem x.pool (E.part x.state) l y.pool (E.part y.state) ∧
      (a = true ∨ y.budget = x.budget))

instance : MulAction (FinPerm 𝔸) (side M sem E F K t).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Desk S E))

abbrev APos := Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × (side M sem E F K t).Q

/-- A run of the focused first segment, with the same accumulating support. -/
def Focus (x : RPos S E) (y : APos M sem E F K t) : Prop :=
  RKnown E K x ∧ y.1 = x.1 ∧
    ∃ c k z, x.2.1.pool.val t = some (c, (y.2.2.1, k)) ∧ y.2.1 = Tree.cut c ∧
      y.2.2.2 = Desk.mk (x.2.1.hole t k) x.2.2.1 x.2.2.2 z ∧
      FitsAt sem (x.2.1.hole t k) (E.part x.2.2.1) z ∧ ∃ w, Join y.2.2.1 z.1 w

def Ready (x : RPos S E) : Prop :=
  LocalEnabled M ∨ ∃ c p, x.2.1.pool.val t = some (c, p) ∧
    M.SafeD sem (fun _ => Set.univ) (fun _ => Set.univ) x.1 c p

end SSA.PoolBisim.Proofs
