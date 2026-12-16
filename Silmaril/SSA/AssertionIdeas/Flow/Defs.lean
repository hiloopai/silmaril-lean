module

public import Silmaril.SSA.AssertionIdeas.Contracts.Thms
public import Silmaril.SSA.AssertionIdeas.Embedding.Thms

/-!
# Unit-action regions with an exact heap guard (§6.7)

Neel Krishnaswami asks about the four fix axioms and the guard rules.
This new example uses a freely varying action and an assertion naming
one heap. No data, control tests on values or loops are needed.
-/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Flow

open Abstract AssertionPowerset _root_.SSA CategoryTheory

inductive Instruction
  | test | step

abbrev sig : Sig where
  Base := Empty
  POp := Empty
  EOp := Instruction
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc _ := .unit
  etrg _ := .unit

abbrev exit : sig.LTy := .arr .unit

/-- Test, run the action, test again. -/
def once {Γ : Ctx sig} : Reg sig Γ exit :=
  .op .test .unit (.op .step .unit (.op .test .unit (.app .stoup .unit)))

def twice : Reg sig [] exit := .slet (.lam once) once

/-- Only the action varies. A test expands to an entry guard. -/
inductive Action : Type → Type → Type
  | step : Action Unit Unit

variable {H S : Type}

def symbols (h : H) : Symbols (State.tests H) Action sig where
  base := Empty.elim
  pop p := p.elim
  eop
    | .test => .gate {z | z.2 = h} (.pure (𝟙 Unit))
    | .step => .call .step

def inst (f : Beh S Unit) : {D A : Type} → Action D A → D → Beh S A
  | _, _, .step, _ => f

noncomputable def run (h : H) (view : S → H) (f : Beh S Unit) (r : Reg sig [] exit) : Beh S Unit :=
  ((symbols h).interpret (State.stateModel view (inst f))).interpL r ()

/-- Filter both endpoints of an arbitrary unit-action relation. -/
noncomputable def cut (P : Set S) (f : Beh S Unit) : Beh S Unit :=
  Ghost.guard P (seq f fun _ => Ghost.guard P (ret ()))

/-- Leaves the entire visible heap untouched. -/
def toggle : Beh (H × Bool) Unit := fun s => Silmaril.Relational.UB.Catastrophic.pure ((), s.1, !s.2)

/-- The largest collection of visible contracts satisfied by skip.
It includes every contract common to all safe actions. -/
def skipContracts (H : Type) : Contracts (State.tests H) Action where
  admits {D _ B} i u p q := ∀ d : D, {s : H | (d, s) ∈ (show Set (D × H) from p)} ⊆
    raw (inst (ret ()) i (u d)) (fun b => {s | ((d, b), s) ∈ (show Set ((D × B) × H) from q)})

end Silmaril.SSA.AssertionIdeas.Flow
