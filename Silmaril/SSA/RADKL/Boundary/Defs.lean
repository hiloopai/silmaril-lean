module

public import Silmaril.SSA.RADKL.Abstract.Thms

/-! Single-location tests for the boundaries of the DKL comparison. -/

@[expose] public section

namespace SSA.RADKL.Boundary

/-- The initial message and an optional later message. Their times are 0 and 2. -/
def old : Msg 1 Bool := ⟨0, false, -1, fun _ => 0⟩

def recent (gap : ℚ) : Msg 1 Bool := ⟨0, true, gap, fun _ => 2⟩

def initial : Mem 1 Bool := {old}

noncomputable def pair (gap : ℚ) : Mem 1 Bool :=
  letI := Classical.decEq (Msg 1 Bool)
  {old, recent gap}

/-- Same-value local update. It can arise abstractly even for pure return. -/
def repeatMsg : Msg 1 Bool := {recent 0 with val := false}

noncomputable def diluted : Trace 1 Bool :=
  letI := Classical.decEq (Msg 1 Bool)
  ⟨old.view, [(initial, {old, repeatMsg})], repeatMsg.view⟩

def skip : Code 1 Bool Bool := .ret false

def discard : Code 1 Bool Bool := .ask 0 (fun _ => skip)

def inspect : Code 1 Bool Bool := .load 0

/-- Successful CAS of false to true, specializing the RMW rule of Fig. 5
to one location and initial view 0. The returned *old value* is false.
The new view is uniquely determined by the chosen right endpoint. -/
def CanUpdate (μ : Mem 1 Bool) : Prop :=
  ∃ m ∈ μ, m.val = false ∧ 0 ≤ m.time ∧ ∃ t : ℚ, m.time < t ∧
    ∀ d ∈ μ, d.time ≤ m.time ∨ t ≤ d.start

/-- The pinned action instead returns true on success. -/
noncomputable def probe : Tree (raSig ℕ Bool).R Bool :=
  Tree.op (⟨.cas, (1, 0, false, true)⟩ : (raSig ℕ Bool).Act)

end SSA.RADKL.Boundary
