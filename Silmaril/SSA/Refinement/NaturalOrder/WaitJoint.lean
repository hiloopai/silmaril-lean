module

public import Silmaril.SSA.Refinement.NaturalOrder.Wait
public import Silmaril.SSA.Refinement.NoFault.Validity.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.WaitJoint

/-!
# A join that never returns

Independent extension of **Neel Krishnaswami**'s N7 to joint deadlock in
*ssa-v2*, concurrent invariant safety §1.3 and refinement §§4.1, 4.5,
revision `a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.NaturalOrder

universe u

open SepAlg Nom Pool Observations
open scoped ProdAlg

/-- Start with one thread forking a child at bottom. After any finite
run, there is already a thread at bottom or one internal step produces
one. No assumption on the parent continuation or environment is needed. -/
theorem fork_bottom {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
    [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
    {M : Machine A S W} {sem : F → Set (Part A W F)} {P Q : F}
    {κ : (thrSigF A F S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF A F S).R X}
    {t : A} {p r s : Part A W F} {D : Finset A} {σ : Cfg A S W F X}
    {E : Pool.Env A W F X} {q : E.Q} {y : Finset A × Cfg A S W F X × E.Q}
    (hb : κ (.inr .unit) = ⊥) (hp : Precise sem P) (he : r ∈ sem P)
    (hj : Join r s p) (ht : σ.pool = FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p))
    (hf : Fits sem σ (E.part q)) (hr : (sys M sem E).Reach (D, σ, q) y) :
    y.2.1.AtBot ∨ ∃ v, (sys M sem E).step y v ∧ v.2.1.AtBot :=
  Proofs.fork_bottom hb hp he hj ht hf hr

namespace N7

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A}
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- The child never enables the parent to reach its return. -/
theorem never_returns (n : ℕ) (E : Pool.Env A (Heap A) (Std.Fml A) (Val A)) [MulAction (FinPerm A) E.Q]
    {D K q q' t T o σ} (he : Start E D T t emp o q)
    (hf : Fits sem (Cfg.one T t (wait n) emp o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (wait n) emp o, q) (K, σ, q')) :
    ∀ i x r, σ.pool.val i ≠ some (Tree.ret x, r) :=
  Proofs.never_returns n E he hf hr

/-- Autonomous divergence remains possible after every reachable prefix. -/
theorem diverges {n : ℕ} {E : Pool.Env A (Heap A) (Std.Fml A) (Val A)} {q : E.Q}
    {T : Tbl A (Heap A) (Std.Fml A)} {t : A} {o : Option (Std.Fml A)}
    {y : Finset A × Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) (Val A) × E.Q}
    (hf : Fits sem (Cfg.one T t (wait n) emp o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (wait n) emp o, q) y) :
    (sys M sem E).Div y :=
  Proofs.diverges hf hr

/-- The fifth test counts only non-bottom live states. Neither side
can witness joint deadlock. -/
theorem joint_bot (n : ℕ) :
    Order M sem {dead} (fun _ => ∅) D (wait n) ⊥ emp ∧
      Order M sem {dead} (fun _ => ∅) D ⊥ (wait n) emp :=
  Proofs.joint_bot n

/-- The unreachable results are also indistinguishable on the five-clause
no-fault domain. -/
theorem noFault_wait (m n : ℕ) :
    NoFault.EquivS M sem (fun _ => ∅) D (wait m) (wait n) emp :=
  ⟨NoFault.of_observations ((joint_bot m).1.trans (joint_bot n).2),
   NoFault.of_observations ((joint_bot n).1.trans (joint_bot m).2)⟩

/-- This counterexample is confined to partial correctness. A still,
empty environment already witnesses failure of the all-environment run test. -/
theorem not_total (n : ℕ) :
    ¬ NoFault.RunTotal M sem Set.univ (fun _ => ∅) D (wait n) emp :=
  Proofs.not_total n

end N7
end SSA.Refinement.NaturalOrder
