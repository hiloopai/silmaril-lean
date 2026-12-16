module

public import Silmaril.SSA.ExecutionComparison.Choice.Thms

/-! New test of the M5 variant in Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/proofs-machine.md`. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.ConcurrentAudit.Variant

open ExecutionComparison.Choice

/-- The initial round can enter any finite countdown. -/
abbrev State := Unit ⊕ Count

/-- After the initial round the count decreases to zero, then the loop exits. -/
def next : State → Count → Unit ⊕ State
  | .inl (), n => .inr (.inr n)
  | .inr ⟨0⟩, _ => .inl ()
  | .inr ⟨n+1⟩, _ => .inr (.inr ⟨n⟩)

/-- Every round performs an actual inhale of the empty heap.
Only the first round uses its witness. -/
noncomputable def body (x : State) : Tree S.R (Unit ⊕ State) :=
  (choose ()).bind fun n => Tree.ret (next x n)

end SSA.ConcurrentAudit.Variant
