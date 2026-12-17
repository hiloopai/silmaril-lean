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

/-- Extend E by bindings at an observer label. A binding can enter a middle state storing the actual
successor of E and an interim part. Its sole observer move is quiet and unmarked. -/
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

/-- Require each label to avoid the protected names before and after the move. Newly protected names
must come from the move’s fresh set. -/
structure Env.Conf [Nominal 𝔸 X] (E : SSA.Pool.Env 𝔸 W Fml X) (wt : E.Q → Finset 𝔸) : Prop where
  /-- The label avoids both protected sets. -/
  lbl : ∀ q B N l acc q', E.move q B N l acc q' →
    Disjoint l.names (wt q) ∧ Disjoint l.names (wt q')
  /-- Growth is bounded by the made names. -/
  grow : ∀ q B N l acc q', E.move q B N l acc q' → wt q' ⊆ wt q ∪ B

end SC.Pool

end SSA

namespace SSA.Pool.Env
export _root_.SSA.SC.Pool.Env (late lateMulAction Conf)
end SSA.Pool.Env
