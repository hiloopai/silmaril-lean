module

public import Silmaril.Calculi.ForspImplementations.Defs
public import Silmaril.Calculi.ForspElgot.Defs

/-! # Changing the carriers of an unbounded Forsp interpretation -/

@[expose] public section
namespace Silmaril.Calculi

open Forsp ForspElgot

universe u

namespace Forsp.Carriers

variable (A : Carriers)

abbrev Outcome := ForspElgot.Outcome A.S A.E A.K A.W
abbrev ValueObservation := Except (Fault A.S) A.Value × A.Store
abbrev observed := lists A.S A.D A.P A.W

variable [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]

/-- Project the final store on both success and failure. -/
def viewOutcome : A.Outcome → A.observed.Outcome
  | .ok st => .ok (st.view id)
  | .error (e, st) => .error (e, st.view id)

def viewValue (v : A.ValueObservation) : A.observed.ValueObservation :=
  (v.1, v.2.view id)

end Forsp.Carriers

namespace Forsp.Map

variable {S D P W T U Q X : Type} (f : Map S D P W T U Q X)

def outcome : (Carriers.lists S D P W).Outcome → (Carriers.lists T U Q X).Outcome
  | .ok st => .ok (f.store st)
  | .error (e, st) => .error (f.fault e, f.store st)

/-- Map the extracted value or fault and the residual store. -/
def valueObservation (v : (Carriers.lists S D P W).ValueObservation) :
    (Carriers.lists T U Q X).ValueObservation :=
  ((v.1.map f.obj).mapError f.fault, f.store v.2)

end Forsp.Map

namespace ForspElgot.Interpretation

variable {m : Type → Type u} [Monad m] {A : Carriers}
variable [DecidableEq A.S] [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]

/-- A handler on concrete storage projects to the portable handler
with the same effects, including the store returned by a failing action. -/
def Projects (I : Interpretation A m) (J : Interpretation A.observed m) : Prop :=
  I.rules = J.rules ∧ ∀ p st,
    J.handler p (st.view id) = (fun a : A.Reply => (a.1, a.2.view id)) <$> I.handler p st

variable [Elgot.Iterate m] (I : Interpretation A m)

/-- Interpret control with arbitrary saved frames. -/
abbrev config (c : A.Config) : m A.Outcome := denoteConfig I.rules I.handler c

/-- Run the state and exception layers of the bundled value computation. -/
abbrev eval (b : A.Value) (st : A.Store) : m A.ValueObservation :=
  (I.expression b).run.run st

end ForspElgot.Interpretation

namespace Forsp

/-- Embed a concrete total handler into the chosen effects. -/
def Implementation.elgot (I : Implementation) (m : Type → Type u) [Pure m] :
    Interpretation I.types m :=
  ⟨I.rules, fun p st => pure (I.handler p st)⟩

def LawfulImplementation.portableElgot (I : LawfulImplementation) (m : Type → Type u) [Pure m] :
    Interpretation I.model.types m :=
  ⟨I.model.rules, fun p st => pure (I.portable p st)⟩

end Forsp
end Silmaril.Calculi
