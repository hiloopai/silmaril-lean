module

public import Silmaril.SSA.PowersetLaws.Thms
public import Silmaril.SSA.AssertionSigma.Heap.Thms

/-!
# Restricting continuations of an integer loop

Neel Krishnaswami, *ssa-v2*, `notes/lab-sigma.md` §7 and
`notes/lab-assertions-ideas.md` §6.3. See NOTICES/KrishnaswamiSSA.
This new comparison uses external may tests on the actual λ_lab regions.
The integer is an input and the successful exit returns unit on the same heap.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetObservation

open PowersetLaws AssertionSigma

abbrev Input := ℤ × integers.State
abbrev Output : Type := (PUnit × integers.State) ⊕ PUnit

def returned (h : integers.State) : Output := .inl (.unit, h)

/-- Use the tagged interpretation of the powerset behaviour. Neither
of the programs compared below can fault. -/
noncomputable def results (t : _root_.SSA.Reg integers.sig [intTy] Exit) (p : Input) : Set Output :=
  reified (integers.spec.run t (.unit, p.1) .unit) p.2

/-- The same inputs and regions as in `PowersetLaws.Valid`, tested by B. -/
def Equation (B : Tests Output) (n : ℕ) : Prop :=
  Agrees B Set.univ (results (search n)) (results jump)

/-- The integer input is discrete. Observations of the heap are upward
closed under extension. -/
def inputOpen : Tests Input :=
  {P | ∀ x, {h | (x, h) ∈ P} ∈ heapOpen integers.State}

end Silmaril.SSA.PowersetObservation
