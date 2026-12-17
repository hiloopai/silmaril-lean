module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Observer.SplitJoin.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms

/-!
# A one-lock test of compactness on the standard heap

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

/-- Lock 0 protects location 1. The only thread has ID 2. -/
def names : Finset ℕ := {0, 1, 2}

def predicate : (thr ℕ).Fml := ⟨.ptAny 1, 0⟩

abbrev share (held : Bool) : Owned := cell (Heap ℕ) 0 (halfCell held predicate)

abbrev data (v : Val ℕ) : Owned := (Heap.single 1 v, emp)

abbrev holding (v : Val ℕ) : Owned := (Heap.single 1 v, (share true).2)

def table := (heldTbl (W := Heap ℕ) 0 predicate).lkIns 0 (predicate, .free (data (.num 0)))

/-- The first phase can accumulate any finite budget. Once
committed, the budget can never be increased. -/
inductive Stage
  | count (n : ℕ)
  | trial (n : ℕ)
  | spend (n : ℕ)
  | extra
  | serve

instance : Nominal ℕ Stage := Nominal.discrete _ _

def flip {X} (l r : (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inl (.inl .flip), PUnit.unit⟩ (Sum.elim (fun _ => l) (fun _ => r))

def setOne {X} (c : (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inl (.inl .write), (1, Val.num 1)⟩ (fun _ => c)

def send {X} (c : (thr ℕ).Tr X) : (thr ℕ).Tr X := acquireN 0 (setOne (releaseN 0 c))

def body : Stage → (thr ℕ).Tr (Unit ⊕ Stage)
  | .count n => flip (Tree.ret (.inr (.count (n + 1)))) (Tree.ret (.inr (.trial n)))
  | .trial n => flip (Tree.ret (.inr (.spend n))) (Tree.ret (.inr (.count 0)))
  | .extra => flip (Tree.ret (.inr .serve)) (Tree.ret (.inr (.count 0)))
  | .serve => send (Tree.ret (.inr .serve))
  | .spend 0 => flip (Tree.ret (.inr (.spend 0))) (Tree.ret (.inr (.spend 0)))
  | .spend (n + 1) => send (Tree.ret (.inr (.spend n)))

abbrev run := Tree.dagger body

/-- Cap the perpetual sender, leaving the finite branch intact. -/
def fallback : Stage → (thr ℕ).Tr Unit
  | .extra => run (.count 0)
  | .serve => run (.spend 0)
  | s => run s

/-- The observer can acquire only when it would receive a one.
It resets the value to zero before releasing the lock. -/
inductive Phase
  | wait | clear | unlock

instance : Nominal ℕ Phase := Nominal.discrete _ _

def part : Phase → Owned
  | .wait => share false
  | .clear => holding (.num 1)
  | .unlock => holding (.num 0)

abbrev Label := MvLbl ℕ (Heap ℕ) (thr ℕ).Fml Unit

inductive Event : Phase → Label → Bool → Phase → Prop
  | read : Event .wait (.node (.acquire 0 (data (.num 1)))) true .clear
  | clear : Event .clear .quiet false .unlock
  | unlock : Event .unlock (.node (.release 0 (data (.num 0)))) false .wait

abbrev observer : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit where
  Q := Phase
  part := part
  move q B N l b r := B = ∅ ∧ N = ∅ ∧ Event q l b r

def word : Tail observer := some fun _ =>
  (⟨⟨_, _, _, _, _, _, rfl, rfl, .read⟩, rfl⟩,
    [⟨_, _, _, _, _, _, rfl, rfl, .clear⟩, ⟨_, _, _, _, _, _, rfl, rfl, .unlock⟩])

abbrev Config := Cfg ℕ (model ℕ).sig (Heap ℕ) (thr ℕ).Fml Unit

abbrev atStage (s : Stage) : Config := Cfg.one table 2 (run s) (share false) none

def initial := atStage (.count 0)

abbrev system := sys (model ℕ).Mt (thr ℕ).sem observer
abbrev scheduled := sys (model ℕ).Mt (thr ℕ).sem (along names word)

end
end SSA.Designated.SC.Std.LockBudget
