module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Thms

/-! Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §4.11 and
`invariant-safety.md` §§1, 4 at `a2ebf544f396e3308a97fe978015623e04822480`.
New Silmaril constructions on the released SC pool. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Extend an observer with a terminal state for every possible collection.
Keep the old observer state, the complete label and its new resources. -/
abbrev State (E : Pool.Env A W F X) := E.Q ⊕ (E.Q × MvLbl A W F X × Part A W F)

/-- Either follow the observer or collect a result and finish observing.
No branch tests a postcondition, an id or a set of known names. -/
inductive Record (E : Pool.Env A W F X) :
    State E → Finset A → Finset A → MvLbl A W F X → Bool → State E → Prop
  | follow {q q' B N l b} : E.move q B N l b q' → Record E (.inl q) B N l b (.inl q')
  | collect {q t x p o r g} : Join p (optTok W t o) r → Join (E.part q) r g →
      Record E (.inl q) ∅ ∅ (.cont t x p o) false (.inr (q, .cont t x p o, g))

def recorder (E : Pool.Env A W F X) : Pool.Env A W F X where
  Q := State E
  part := Sum.elim E.part fun z => z.2.2
  move := Record E

instance (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] : MulAction (FinPerm A) (recorder E).Q :=
  inferInstanceAs (MulAction (FinPerm A) (State E))

/-- A reachable outbox entry beside the original observer. The observation
includes the run token but hides the intermediate pool and its knowledge. -/
def Seen (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (u₀ : Finset A × Pool.Cfg A S W F X × E.Q) (q : E.Q) (t : A) (x : X)
    (p : Part A W F) (o : Option F) : Prop :=
  ∃ D σ, (sys M sem E).Reach u₀ (D, σ, q) ∧ σ.out.val t = some (x, p) ∧ σ.tok.val t = o

/-- The outbox clause (R-r), including exclusion of returns by other threads.
Stopping is a separate event and has no entry here. -/
def Returns (M : Machine A S W) (sem : F → Set (Part A W F))
    (Post : Finset A → Set (X × Part A W F)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
    s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    ∀ D' σ q', (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D', σ, q') →
    ∀ i x r, σ.out.val i = some (x, r) → i = t ∧ (x, r) ∈ Post D'

/-- On knowledge sets containing the initial names and the observed value
and part, extra known names have no bearing on membership. -/
def Independent (s : Finset A) (Post : Finset A → Set (X × Part A W F)) : Prop :=
  ∀ D D' z, s ∪ supp z ⊆ D → s ∪ supp z ⊆ D' → z ∈ Post D → z ∈ Post D'

end SSA.Refinement.Outbox
