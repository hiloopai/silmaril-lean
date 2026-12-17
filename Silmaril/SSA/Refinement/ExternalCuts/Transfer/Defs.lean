module

public import Silmaril.SSA.Refinement.ExternalCuts.Defs
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms

/-!
# Testing external waits

Use the named observers and the waiting relation of Neel Krishnaswami's SC pool.
-/

@[expose] public section

universe u

namespace SSA.ExternalCuts

open Nom Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
  (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
  (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml)

/-- Some legal experiment reaches this external action with every live
thread waiting. The environment itself may still have moves. -/
def JointWaitTest (a : (thrSigF 𝔸 Fml S).Act) : Prop :=
  ∃ (E : Pool.Env 𝔸 W Fml X) (_ : MulAction (FinPerm 𝔸) E.Q) (D : Finset 𝔸)
    (q : E.Q) (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml),
    s ⊆ D ∧ Start E D T t p o q ∧ StopOk sem Sp o ∧ Fits sem (Cfg.one T t c p o) (E.part q) ∧
    ∃ D' σ q' z u κ r, (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D', σ, q') ∧
      FitsAt sem σ (E.part q') z ∧ σ.pool.val u = some (Tree.node a κ, r) ∧
      External σ (E.part q') u a ∧
      ∀ v k f, σ.pool.val v = some (k, f) → Waits M D' σ z k

/-- Each reached external acquire or join admits a joint wait test.
The test may use another frame and schedule at the same input. -/
def ExposesWaits : Prop :=
  AllCuts M sem Sp s c p (fun a r => ¬ thrGen .nb a r → JointWaitTest M sem Sp s c p a)

/-- In each reachable nonempty pool where all threads wait, at least one
wait is external. This excludes a deadlock visible only at private names. -/
def VisibleWaits : Prop :=
  ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ D' σ q' z,
      (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D', σ, q') → FitsAt sem σ (E.part q') z →
      σ.pool.dom ≠ ∅ → (∀ v k f, σ.pool.val v = some (k, f) → Waits M D' σ z k) →
      ∃ u a κ r, σ.pool.val u = some (Tree.node a κ, r) ∧ External σ (E.part q') u a

end SSA.ExternalCuts
