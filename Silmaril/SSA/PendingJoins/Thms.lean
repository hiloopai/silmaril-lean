module

public import Silmaril.SSA.PendingJoins.Defs
import Silmaril.Proofs.SSA.PendingJoins.Parallel

/-!
# Outer equations for pending children on the standard heap

Independent derivations in Neel Krishnaswami's original threaded rules.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/pending-joins.md`.
-/

public section
namespace Silmaril.SSA.PendingJoins

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
  {r s t : NoExit N Γ} {P : CAssn (thr N) Γ} {ε : Fx}
local notation "D" => CDer (specs N) (eff N) (ax N)

/-- Forget just the effect guarantee in a partial typing from the empty resource. -/
theorem fromEmpty (h : D (.reg .part .top r .emp ε)) : FromEmpty r :=
  .subEffectReg _ h (Fx.le_none _)

/-- Carry an arbitrary resource beside a region with no exits. -/
theorem FromEmpty.frame (h : FromEmpty r) (F : CAssn (thr N) Γ) :
    D (.reg .part .top r F Fx.none) :=
  Arguments.framed h F

theorem parallel_type (h : FromEmpty r) (k : FromEmpty s) : FromEmpty (parallel r s) :=
  Arguments.parallel_type h k

/-- Only the child needs a typing from the empty resource. -/
theorem joined_type (h : FromEmpty r) (k : D (.reg .part .top s P ε)) :
    D (.reg .part .top (joined r s) P Fx.none) :=
  Arguments.tySpawn h (Arguments.tyJoin _ ((CDer.subEffectReg _ k (Fx.le_none _)).wk' ax_substClosed _))

/-- The child's empty exit makes the parent's continuation unreachable. -/
theorem joined_eq (h : FromEmpty r) (k : D (.reg .part .top s P ε)) :
    EqualAt P (joined r s) r :=
  Arguments.absorb h (.subEffectReg _ k (Fx.le_none _))

/-- Exchange the child and parent while leaving the new handle unjoined. -/
theorem parallel_comm (h : FromEmpty r) (k : FromEmpty s) :
    EqualAt P (parallel r s) (parallel s r) :=
  Arguments.extend (Arguments.parallel_comm h k) P

/-- Reassociate three no-exit regions at any frame. -/
theorem parallel_assoc (h : FromEmpty r) (k : FromEmpty s) (m : FromEmpty t) :
    EqualAt P (parallel (parallel r s) t) (parallel r (parallel s t)) :=
  Arguments.extend (Arguments.parallel_assoc h k m) P

/-- Rewrite a parent using an equation at the empty resource. -/
theorem parallel_cong_right (h : FromEmpty r) (e : EqualAt .emp s t) :
    EqualAt P (parallel r s) (parallel r t) :=
  Arguments.extend (Arguments.parallel_cong_right h e) P

universe u v
variable {A : Sort u} {B : Sort v}

/-- A separating invariant must distinguish immediate join from pending
execution in at least one orientation of this very pair. -/
theorem detects_join (h : FromEmpty r) (k : FromEmpty s)
    (observe : NoExit N Γ → A) (sound : ∀ a b, EqualAt P a b → observe a = observe b)
    (different : observe r ≠ observe s) :
    observe (joined r s) ≠ observe (parallel r s) ∨ observe (joined s r) ≠ observe (parallel s r) :=
  Arguments.detects_join h k observe sound different

/-- If spawn respects the parent's interpretation and fresh joins are
invisible there, every such pair has the same observation. -/
theorem invisible_join (h : FromEmpty r) (k : FromEmpty s)
    (observe : NoExit N Γ → A) (parent : NoExit N (.base .tid :: Γ) → B)
    (sound : ∀ a b, EqualAt P a b → observe a = observe b)
    (fork : ∀ c a b, parent a = parent b → observe (spawn c a) = observe (spawn c b))
    (skip : ∀ a : NoExit N Γ, parent (.join (.var .z) a.wk) = parent a.wk) :
    observe r = observe s := by
  by_contra d
  exact (detects_join h k observe sound d).elim
    (fun j => j (fork _ _ _ (skip _))) (fun j => j (fork _ _ _ (skip _)))

end Silmaril.SSA.PendingJoins
