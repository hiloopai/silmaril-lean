module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolNamesMade.Thms
public import Mathlib.Algebra.Group.Action.Sum

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLate.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA
open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- **`E` with bindings.**  A state is a state of `E`, or a middle state: a state of `E` with the part that
is shown.  A move of `E` is a move.  At a label `l` at which the state `x` may be bound to `y`, a move of `E`
from `y` with the label `l` is a move from `x` to a middle state, which shows a part that the label can
come to from the part of `x`; from the middle state a quiet move, not marked, goes to the state after
the move of `E`. -/
def Env.late (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    (Bd : E.Q → MvLbl 𝔸 W Fml X → E.Q → Prop) : SSA.Pool.Env 𝔸 W Fml X where
  Q := E.Q ⊕ (E.Q × Part 𝔸 W Fml)
  part y := match y with
    | .inl x => E.part x
    | .inr x => x.2
  move y B N l acc y' := match y, y' with
    | .inl x, .inl x' => E.move x B N l acc x'
    | .inl x, .inr x' => ∃ y₀, Bd x l y₀ ∧ E.move y₀ B N l acc x'.1 ∧ MvOk sem (E.part x) l x'.2
    | .inr x, .inl x' => x' = x.1 ∧ B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ acc = false
    | .inr _, .inr _ => False

instance Env.lateMulAction (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (Bd : E.Q → MvLbl 𝔸 W Fml X → E.Q → Prop) :
    MulAction (FinPerm 𝔸) (Env.late sem E Bd).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (E.Q ⊕ (E.Q × Part 𝔸 W Fml)))

/-- **The environment is confined to `wt`.**  No label of a move names a name of `wt` of the state
before the move, or of the state after it; and `wt` of the state after has the names of `wt` of the
state before and names that the move makes. -/
structure Env.Conf [Nominal 𝔸 X] (E : SSA.Pool.Env 𝔸 W Fml X) (wt : E.Q → Finset 𝔸) : Prop where
  /-- the label names no name of `wt` -/
  lbl : ∀ q B N l acc q', E.move q B N l acc q' →
    Disjoint l.names (wt q) ∧ Disjoint l.names (wt q')
  /-- `wt` grows by names that the move makes -/
  grow : ∀ q B N l acc q', E.move q B N l acc q' → wt q' ⊆ wt q ∪ B

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

end SC.Pool

end SSA

namespace SSA.Pool.Env
export _root_.SSA.SC.Pool.Env (late lateMulAction Conf)
end SSA.Pool.Env
