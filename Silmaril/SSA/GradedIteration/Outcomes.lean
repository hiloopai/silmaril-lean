module

public import Silmaril.SSA.GradedIteration.Filtration
public import Silmaril.SSA.Krishnaswami.Model.RelEEC.Thms

/-!
# Grading Neel Krishnaswami's reachability model

A relation records finite exits. The first flag permits an empty exit
set. The second permits multiple distinct results. Nonemptiness means
that *some* run exits. Infinite paths are invisible to this observation.
-/

@[expose] public section

namespace SSA.GradedIteration.Outcomes

universe u
variable {X A B : Type u}

abbrev Flags := Bool × Bool

def loop : ClosureOperator Flags := withLoop (true, false)

def fits (q : Flags) (s : Set A) : Prop :=
  (q.1 = false → s.Nonempty) ∧ (q.2 = false → s.Subsingleton)

def bounded (q : Flags) (f : X → Set A) : Prop := ∀ x, fits q (f x)

/-- Pointwise return type at a grade in the relational model. -/
def Result (q : Flags) (A : Type u) := {s : Set A // fits q s}

def returns (q : Flags) : {f : X → Set A // bounded q f} ≃ (X → Result q A) where
  toFun f x := ⟨f.val x, f.property x⟩
  invFun h := ⟨fun x => (h x).val, fun x => (h x).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- B is the accepted payload and A is the ambient exit interface. -/
def handlers (q : Flags) :
    {f : X × B → Set A // bounded q f} ≃ (X → B → Result q A) :=
  (returns q).trans (Equiv.curry X B (Result q A))

/-- Every result is an immediate exit. -/
def choose (B : Type u) : PUnit.{u+1} × PUnit.{u+1} → Set (B ⊕ PUnit.{u+1}) :=
  fun _ => Set.range Sum.inl

end SSA.GradedIteration.Outcomes
