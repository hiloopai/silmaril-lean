module

public import Silmaril.Computability.Pds.PackSolver.Thms
public import Silmaril.Computability.Pds.Raw.Thms

/-!
# The PackSolver, run in the kernel

Actual `Encode.encQuery` bits, from the packer's raw start through the handoff, the prepared
query machine on the shared frame and the answer read, to the halt.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace Silmaril.Computability.Pds.PackSolver.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.PackSolver
open Turing

/-- Step a joined machine to its halt: the count and the final state. -/
def runTo {Λ : Type} (M : Λ → TM2.Stmt oalph Λ OSt) :
    Nat → Nat → TM2.Cfg oalph Λ OSt → Option (Nat × OSt)
  | 0, _, _ => none
  | f + 1, k, c =>
      match TM2.step M c with
      | none => some (k, c.var)
      | some c' => runTo M f (k + 1) c'

/-- The PackSolver from the packer's raw start on `bs`: the halting count and its answer. -/
def probe (bs : List Bool) : Option (Nat × Bool) :=
  (runTo packSolve 5000 0 (frontCfg (pcfg .start packEntry bs [] noCtr noRec) wStart
    (fun _ => []))).map fun p => (p.1, answerOf p.2)

/-- One declaration, one letter, one rule popping it and pushing nothing — so `(0, [0])`
reaches the (empty) target set only through the rule's vacuous branching — and an input
automaton with **no** edges and no finals. -/
def qA : Query where
  states := [Sum.inl 0]
  letters := [0]
  rules := [⟨0, 0, []⟩]
  edges := []
  final := []
  queryState := Sum.inl 0
  stack := [0]

/-- The same query about the empty stack: no rule applies and no final state is declared. -/
def qR : Query := { qA with stack := [] }

example : Checker.valid qA = true ∧ Checker.valid qR = true := by decide

example : Checker.decideEncodedReach (encQuery qA) = true := by decide

example : Checker.decideEncodedReach (encQuery qR) = false := by decide

/-- **Accepting**: the packer, the handoff, the prepared query machine and the read. -/
example : probe (tokensBits (encQuery qA)) = some (1464, true) := by decide

/-- **Rejecting**. -/
example : probe (tokensBits (encQuery qR)) = some (1070, false) := by decide

/-- The theorem, on the accepting raw bits. -/
example : ∃ (j : Nat) (b : Bool) (w' : WSt) (S' : ∀ k : OStk, List (oalph k)),
    RunsTo packSolve j (frontCfg (pcfg .start packEntry (tokensBits (encQuery qA)) [] noCtr
      noRec) wStart (fun _ => [])) ⟨none, (if b then .accept else .reject, w'), S'⟩ ∧
    (b = true ↔ qA.system.Reaches (Saturation.configSet qA.automaton)
      (Checker.queryConfig qA)) := by
  obtain ⟨j, b, w', S', _, hr, hb⟩ :=
    packSolve_run (Raw.rawQuery_encQuery qA) (by decide)
  exact ⟨j, b, w', S', hr, hb⟩

end Silmaril.Computability.Pds.PackSolver.Examples

end
