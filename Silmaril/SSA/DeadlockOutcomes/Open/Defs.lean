module

public import Silmaril.SSA.DeadlockOutcomes.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawAcquire.Thms

/-!
# A blocking observation at an environment endpoint

New clause for Neel Krishnaswami's *SSA v2*, `notes/concurrent/model.md` §5.10
and decision 30 in `notes/lab-assertions-fork.md`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.DeadlockOutcomes

open Nom Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- A thread is waiting on a held lock or on a running joinable thread. -/
def Waiting (σ : Cfg 𝔸 S W Fml X) (tr : Tree (thrSig 𝔸 S).R X) : Prop :=
  (∃ ℓ : 𝔸, ∃ κ, tr = Tree.node ⟨.inr .acquire, ℓ⟩ κ ∧
    (σ.lk.val ℓ).map (fun e => e.2.st) = some LockSt.held) ∨
  ∃ a : 𝔸, ∃ κ Q, tr = Tree.node ⟨.inr .join, a⟩ κ ∧ σ.th.val a = some (Q, .running)

/-- All local threads are waiting. Ended threads must have left the pool.
The environment may still be able to unblock it. -/
def AllWaiting (σ : Cfg 𝔸 S W Fml X) : Prop :=
  σ.pool.dom.Nonempty ∧ ∀ t c p, σ.pool.val t = some (c, p) → Waiting σ (Tree.forget c)

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- The second way the scheduler can block is to select an empty base action.
This is tested at the whole, including the environment part. -/
def EmptyAction (σ : Cfg 𝔸 S W Fml X) (w : W) : Prop :=
  ∃ t c p, ∃ (k : S.Kind) (v : S.Arg k), ∃ κ, σ.pool.val t = some (c, p) ∧
    Tree.forget c = Tree.node ⟨.inl k, v⟩ κ ∧ M.step ⟨k, v⟩ w = some ∅

/-- A finite run reaches the specified endpoint, where the pool blocks
if the environment makes no further move. -/
def BlockedAt (E : Pool.Env 𝔸 W Fml X) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q q' : E.Q) : Prop :=
  ∃ D' σ' z, (sys M sem E).Reach (D, σ, q) (D', σ', q') ∧
    FitsAt sem σ' (E.part q') z ∧ (AllWaiting σ' ∨ EmptyAction M σ' z.1)

/-- The extra may-observation, quantified over the same tests as `Pool.ShowsLeS`. -/
def BlockLe (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
    (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q →
    StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
      BlockedAt M sem E D (Cfg.one T t c p o) q q' →
      BlockedAt M sem E D (Cfg.one T t c' p o) q q'

/-- Retain both safety obligations and the four observations of the original order. -/
def MayLe (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  LeS M sem Sp s c c' p ∧ BlockLe M sem Sp s c c' p

/-- Keep the old order but reverse the implication for possible blocking. -/
def PartialLe (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  LeS M sem Sp s c c' p ∧ BlockLe M sem Sp s c' c p

/-- A sufficient, contextual side condition for retaining an old equation. -/
def NeverBlocks (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
    (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q →
    StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
      ¬ BlockedAt M sem E D (Cfg.one T t c p o) q q'

end SSA.DeadlockOutcomes
