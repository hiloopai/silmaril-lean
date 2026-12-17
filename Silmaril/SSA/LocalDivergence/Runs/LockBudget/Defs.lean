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

namespace Child

/-- Transfer the entire half-share to a child. Its parent detaches
and keeps running with the empty part. -/
def pre : (thr ℕ).Fml := ⟨.lock (1 / 2) (by norm_num) (by norm_num) 0 (.ptAny 1) 0, 0⟩

/-- At entry, choose the service mode. Later, only a remembered value
crosses feedback. -/
abbrev Input (X : Type) := Stage ⊕ X

def invariant (X : Type) : Set (Input X × Owned) :=
  {z | z.2 = z.1.elim (fun _ => share false) (fun _ => emp)}

def detach {X} (i : ℕ) (u : (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inr .detach, i⟩ (fun _ => u)

def launch {X} (k : ℕ → (thr ℕ).Tr X) (u : (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inr .fork, (pre, SplitJoin.emptyPost)⟩ (Sum.elim (fun i => detach i (k i)) (fun _ => u))

def parent {X : Type} (remember : ℕ → X) : Input X → (thr ℕ).Tr (Unit ⊕ Input X)
  | .inl s => launch (fun i => Tree.ret (.inr (.inr (remember i)))) (Tree.bind (run s) (fun _ => ⊥))
  | .inr x => flip (Tree.ret (.inr (.inr x))) (Tree.ret (.inr (.inr x)))

/-- Forget the child ID after detach. Preserve the mode at entry. -/
def erase : Input ℕ → Input Unit := Sum.map id (fun _ => ())

abbrev source := parent id
abbrev target := parent (fun _ => ())

def entry (s : Stage) : Config := Cfg.one table 2 (Tree.dagger target (.inl s)) (share false) none

/-- The forked child has no handle in the table and retains its run
token. Its parent owns nothing and can always take another turn. -/
def Live (σ : Config) (s : Stage) : Prop :=
  σ.pool.val 3 = some (run s, share false) ∧ σ.pool.val 2 = some (run (.spend 0), emp) ∧
    σ.tok.val 3 = some SplitJoin.emptyPost ∧ σ.th.val 3 = none ∧ σ.pool.dom = {2, 3}

/-- An actual turn of actor `i` with the observer waiting,
including the reservation update. -/
def Turn (D : Finset ℕ) (σ : Config) (i : ℕ) (V : Finset ℕ) (ρ : Config) : Prop :=
  ∃ z N, FitsAt (thr ℕ).sem σ (share false) z ∧ Step (model ℕ).Mt (thr ℕ).sem σ (share false) i ∅ N ρ ∧
    V = D ∪ N ∪ supp z.1

/-- One infinite execution after fork and detach. Both threads can
take turns at each position. Every budget is still possible, but no
marked infinite run is. Permutations act on the whole configuration. -/
structure Counting (s : Stage) (D : Finset ℕ) (x : ℕ → Config) : Prop where
  reach : system.SReach (names, entry s, .wait) (D, x 0, .wait)
  live : ∀ i, Live (x i) (.count i)
  parent : ∀ i, Turn D (x i) 2 D (x i)
  child : ∀ i, Turn D (x i) 3 D (x (i + 1))
  disabled : ∀ i b t, ¬ system.move (D, x i, .wait) b t
  many : ∀ i, Sys.MarkBudget.Many scheduled (D, x i, ⟨.wait, [], 0⟩)
  no : ∀ i, ¬ system.Inf (D, x i, .wait)
  leaves : ∀ i, ∃ m, ∀ j ≥ m, ∀ π : FinPerm ℕ, π • x j ≠ x i

end Child

end
end SSA.Designated.SC.Std.LockBudget
