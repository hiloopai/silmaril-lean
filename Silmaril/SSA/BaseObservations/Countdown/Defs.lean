module

public import Silmaril.SSA.ExecutionComparison.Choice.Thms

/-! The other simulation in Neel Krishnaswami's λ_lab §6.2 (M6)
and the variant example in §3.10. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

noncomputable section

namespace SSA.BaseObservations.Countdown

open ExecutionComparison.Choice

/-- An empty family gives a blocked step, even at the empty heap. -/
def impossible : Fam ℕ Count W :=
  ⟨fun _ => ∅, ∅, fun _ _ _ => Set.smul_set_empty⟩

def stop : Tree S.R Count := inhaleT (heapSig ℕ) SortCode.count impossible

/-- The left body goes straight back to the header. -/
def repeatBody (_ : Unit) : Tree S.R Bit := Tree.ret (.inr ())

/-- This version of the right body blocks at zero. -/
def drain : Count → Tree S.R (Unit ⊕ Count)
  | ⟨0⟩ => stop.bind (fun n => Tree.ret (.inr n))
  | ⟨n+1⟩ => Tree.ret (.inr ⟨n⟩)

/-- The tagged entry precedes all finite countdowns. -/
abbrev Phase := Unit ⊕ Count

/-- A single loop, with an unbounded choice on its first round only. -/
def load : Phase → Tree S.R (Unit ⊕ Phase)
  | .inl _ => (choose ()).bind (fun n => Tree.ret (.inr (.inr n)))
  | .inr ⟨0⟩ => Tree.ret (.inl ())
  | .inr ⟨n+1⟩ => Tree.ret (.inr (.inr ⟨n⟩))

/-- Back edges observed in executions, ordered with the successor first. -/
def Back (w : W) (y x : Phase) : Prop :=
  M.ExitsTo (load x) w (Nom.Res.mk ∅ (Sum.inr y, w))

end SSA.BaseObservations.Countdown
