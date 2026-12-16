module

public import Silmaril.SSA.FairPools.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms

/-!
# Waiting obligations for Neel Krishnaswami's concurrent separation logic

New semantic rules for *ssa-v2*, fork plan §§4.2, 7 (stage 9).
The underlying parts, safety judgment, fork splits and steps are unchanged.
-/

@[expose] public section
universe u
namespace SSA.FairPools.CSL
open Nom Pool
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  (M : Machine A S W) (sem : F → Set (Part A W F))

/-- Eligibility in the closed, resource-annotated semantics. -/
def Ready (g : Part A W F) (D : Finset A) (σ : Cfg A S W F X) (t : A) : Prop :=
  ∃ B N σ', Step M sem σ g t B N σ' ∧ Disjoint B D

/-- The lock is free with a resource satisfying its invariant. -/
def Published (ℓ : A) (σ : Cfg A S W F X) : Prop :=
  ∃ R p, σ.lk.val ℓ = some (R, .free p) ∧ p ∈ sem R

/-- A bounded obligation on a particular thread, continuation and separated
part. It must work beside every compatible environment in a good pool.
Until the goal holds the owner can act, and each of its steps discharges
the obligation or gives a smaller obligation to a live owner. -/
def Duty (G : Cfg A S W F X → Prop) : ℕ → A → Tree (thrSigF A F S).R X → Part A W F → Prop
  | 0, _, _, _ => False
  | n+1, t, c, p =>
    (∃ a κ, c = Tree.node a κ ∧ a.kind ≠ .inr .stop) ∧
    ∀ g D σ, Good M sem D σ g → σ.pool.val t = some (c,p) → ¬ G σ →
      Ready M sem g D σ t ∧ ∀ B N σ', Step M sem σ g t B N σ' → Disjoint B D →
        G σ' ∨ ∃ t' c' p', σ'.pool.val t' = some (c',p') ∧ Duty G n t' c' p'

/-- The goal has a live owner in the pool. -/
def Owed (G : Cfg A S W F X → Prop) (σ : Cfg A S W F X) : Prop :=
  ∃ n t c p, σ.pool.val t = some (c,p) ∧ Duty M sem G n t c p

/-- Closed executions of the original ghost pool beside a fixed frame.
Each turn preserves the source distinction between fresh and learnt names. -/
structure Execution (g : Part A W F) (X : Type u) [Nominal A X] where
  pool : ℕ → Cfg A S W F X
  known : ℕ → Finset A
  pick : ℕ → A
  start : Good M sem (known 0) (pool 0) g
  turn : ∀ k, ∃ B N, Step M sem (pool k) g (pick k) B N (pool (k+1)) ∧
    Disjoint B (known k) ∧ known (k+1) = known k ∪ N

variable {M sem} {g : Part A W F}

def Execution.fair (e : Execution M sem g X) (m : Mode) : Prop :=
  m.fair (fun k => Ready M sem g (e.known k) (e.pool k)) e.pick

open SepAlg
open scoped ProdAlg

/-- A waiting thread took the lock. Its held share and the precise
invariant resource are now joined to its residual part. -/
def Execution.acquired (e : Execution M sem g X) (t ℓ : A)
    (κ : (thrSigF A F S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF A F S).R X)
    (p : Part A W F) (k : ℕ) : Prop :=
  e.pick k = t ∧ (e.pool k).pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ,p) ∧
    ∃ (cl : LCell F) (q r q' p' : Part A W F),
      cl.held = false ∧ Join q (cell W ℓ cl) p ∧ Precise sem cl.fml ∧ r ∈ sem cl.fml ∧
      (e.pool k).lk.val ℓ = some (cl.fml, .free r) ∧
      Join q (cell W ℓ (cl.setHeld true)) q' ∧ Join q' r p' ∧
      (e.pool (k+1)).lk.val ℓ = some (cl.fml, .held) ∧
      (e.pool (k+1)).pool.val t = some (κ PUnit.unit,p')

end SSA.FairPools.CSL
