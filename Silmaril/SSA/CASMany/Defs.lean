module

public import Silmaril.SSA.CASMany.Count.Thms
public import Silmaril.SSA.CASCounterPair.Defs
public import Silmaril.SSA.CASOutcomes.Thms

/-! Neel Krishnaswami's original increment on a finite worker roster.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/cas-many.md`. -/

@[expose] public section
namespace SSA.CASMany

open RAV
variable {A : Type}

abbrev Code (A : Type) := CASCounterPair.Code A

/-- Original iteration at its current argument. At zero this is exactly
`Tree.forget (Atomic.incr (Atomic.CASUse.IFml A) l)`. -/
noncomputable def loop (l : A) (x : Val A) : Code A :=
  Tree.forget (Tree.dagger (Atomic.incrBody (Atomic.CASUse.IFml A) l) x)

variable [DecidableEq A]

abbrev Pool (A : Type) [DecidableEq A] := St A (Atomic.asig A) (Val A)

noncomputable def Tally.code (b : Tally (Thr A)) (l : A) (i : Thr A) : Code A :=
  if i ∈ b.pending then loop l (.num (b.value i)) else Tree.ret (.num (b.value i))

/-- After its turn, a pending thread received a mismatch. -/
def Tally.reply (c : Tally (Thr A)) (i : Thr A) : Val A ⊕ PUnit.{1} :=
  if i ∈ c.pending then .inl (.num (c.value i)) else .inr .unit

def Tally.offset (b : Tally (Thr A)) (i : Thr A) : ℕ :=
  if i ∈ b.pending then b.value i else b.value i + 1

/-- All existing threads, including main, run one increment each.
The final roster retains the return nodes of the workers. -/
structure Roster (l : A) (s : Finset (Thr A)) (b : Tally (Thr A)) (σ : Pool A) : Prop where
  threads : σ.threads = s
  tree : ∀ i ∈ s, σ.tree i = some (b.code l i)

/-- Only the counter history is prescribed. Each message publishes
its own counter timestamp. Other coordinates are unrestricted. -/
structure Numbered (l : A) (t k : ℕ) (h : Hist A) : Prop where
  chain : h.Chain
  first : h.firstTs = t
  last : h.lastTs = t + k
  entry : ∀ j ≤ k, ∃ P, h.msg (t + j) = some (.num j, P) ∧ P.ts l = t + j

/-- RA invariant. All histories off the counter remain in the given frame. -/
structure RState (l : A) (s : Finset (Thr A)) (t : ℕ) (frame : Mem A)
    (b : Tally (Thr A)) (d : Pool A × Views A) (m : Mem A) : Prop where
  roster : Roster l s b d.1
  clock : ∀ i ∈ s, (d.2.view i).ts l = t + b.offset i
  memory : ∃ h, m = frame.insert l ⟨h⟩ ∧ Numbered l t b.writes h

end SSA.CASMany
