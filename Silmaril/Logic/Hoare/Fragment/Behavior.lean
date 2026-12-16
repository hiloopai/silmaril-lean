module

public import Silmaril.Semantics.Calco2019.Examples.SetModels.Nonempty.Thms
public import Silmaril.Semantics.Operational.Policy.Thms

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment


open Semantics.Operational Calco2019.Examples.SetModels
universe u

/-- A boundary observation is a value, a safety failure (`.some .trap`)
or nonprogress (`.none`). A computation always has at least one
observation. Nonprogress may coexist with successful exits. -/
abbrev Behavior (X : Type u) := NonemptyPowerset (Option (Outcome X))

namespace Behavior

variable {X Y Z : Type u}

def done (x : X) : Behavior X := pure (f := NonemptyPowerset) (some (.returned x))
def trap : Behavior X := pure (f := NonemptyPowerset) (some .trap)
def spin : Behavior X := pure (f := NonemptyPowerset) none

/-- Only a successful exit can resume. -/
def resume (k : X → Behavior Y) : Option (Outcome X) → Behavior Y
  | some (.returned x) => k x
  | some .trap => trap
  | none => spin

def bind (m : Behavior X) (k : X → Behavior Y) : Behavior Y :=
  Bind.bind (m := NonemptyPowerset) m (resume k)

/-- Interpret the two non-returning observations independently. -/
def accepts (fault nonprogress : Prop) (Q : X → Prop) : Option (Outcome X) → Prop
  | some (.returned x) => Q x
  | some .trap => fault
  | none => nonprogress

def all (m : Behavior X) (fault nonprogress : Prop) (Q : X → Prop) : Prop :=
  ∀ z ∈ m.val.run, accepts fault nonprogress Q z

def liberal (m : Behavior X) (Q : X → Prop) := all m False True Q

/-- Finiteness and progress. Safety is checked separately by `liberal`. -/
def progress (m : Behavior X) := all m True False (fun _ => True)

def total (m : Behavior X) (Q : X → Prop) := all m False False Q

@[simp] theorem done_bind (x : X) (k : X → Behavior Y) : bind (done x) k = k x :=
  pure_bind (m := NonemptyPowerset) _ (resume k)

@[simp] theorem trap_bind (k : X → Behavior Y) : bind trap k = trap := pure_bind (m := NonemptyPowerset) _ (resume k)

@[simp] theorem spin_bind (k : X → Behavior Y) : bind spin k = spin := pure_bind (m := NonemptyPowerset) _ (resume k)

theorem all_single (z : Option (Outcome X)) (f n : Prop) (Q : X → Prop) :
    all (pure (f := NonemptyPowerset) z) f n Q ↔ accepts f n Q z :=
  ⟨fun h => h z (Elgot.Nondet.mem_pure _),
    fun h _ e => (Elgot.Nondet.mem_pure_iff.mp e).symm ▸ h⟩

@[simp] theorem all_done (x : X) (f n : Prop) (Q : X → Prop) :
    all (done x) f n Q ↔ Q x := all_single _ _ _ _

@[simp] theorem all_trap (f n : Prop) (Q : X → Prop) : all trap f n Q ↔ f := all_single _ _ _ _

@[simp] theorem all_spin (f n : Prop) (Q : X → Prop) : all spin f n Q ↔ n := all_single _ _ _ _

end Behavior

end Silmaril.Logic.Hoare.Fragment
