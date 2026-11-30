module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Reverse.Complete.Defs

/-! # Exact and denotational readback from native finite exits -/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open LambdaSSA (At)
open LambdaSSA.Acyclic (FiniteExit)
open LambdaSSA.Acyclic.Positional.Capture.Reverse

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {d : Nat} {β : BoundCtx τ d} {L : List τ}

/-- Number a program with its original packets and ordered exits. -/
def RankedEntry.ofProgram (p : Program Φ β L) : RankedEntry Φ β L :=
  .ofCheckedTable (show ResultGrammar p.toLetCase from ⟨p, rfl⟩).toTable

/-- Evaluate the packed region once and dispatch its result to the original ordered exits. -/
def finiteExitProgram (c : FiniteExit Φ L β) : Program Φ β L :=
  match L with
  | [] => (c.exits_ne_nil rfl).elim
  | A :: R => ⟨_, c.encode.toLetCase, decoder (rfl : At (A :: R) 0 A) (A :: R) .here⟩

/-- A checked ranked realization at the same ambient and ordered exit interface. -/
def readbackFiniteExitEntry (c : FiniteExit Φ L β) : RankedEntry Φ β L :=
  .ofProgram (finiteExitProgram c)

variable {ε : Type w} {P : InstrSig.WithUniverses.{u, v, w} τ ε}

/-- Both native sides literally render from the ranked packet grammar. -/
def FiniteExitRenderable (e : FiniteExitEquation P) : Prop :=
  (∃ p : Program P.Instr e.1.bound e.1.exits, p.toFiniteExit = e.2.1) ∧
  (∃ q : Program P.Instr e.1.bound e.1.exits, q.toFiniteExit = e.2.2)

/-- Read both native sides back to checked tables with the same index. -/
def readbackFiniteExit (e : FiniteExitEquation P) : RankedEquation P :=
  ⟨e.1, readbackFiniteExitEntry e.2.1, readbackFiniteExitEntry e.2.2⟩

/-- A direct branch equation, at a singleton exit and a single bound input. -/
def branchEquation (A : τ) : FiniteExitEquation P :=
  let side : FiniteExit P.Instr [A] (.snoc .nil A) := .br (i := 0) rfl ⟨.bv 0, .bv⟩
  ⟨⟨1, .snoc .nil A, [A]⟩, side, side⟩

end Silmaril.Isotope.Institution.Acyclic.Captured
