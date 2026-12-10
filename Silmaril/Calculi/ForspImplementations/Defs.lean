module

public import Silmaril.Calculi.Forsp.Storage
public import Silmaril.Calculi.ForspMaps.Defs

/-!
# Forsp implementations and relational models

An implementation can execute without proving any laws. A lawful one
implements a portable handler on list views. A relational model can
also specify partial and nondeterministic primitives.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

/-- A concrete machine with a total primitive handler. -/
structure Implementation where
  types : Carriers
  [symbols : DecidableEq types.S]
  [envOps : EnvOps types.S types.Value types.E]
  [stackOps : StackOps types.Value types.K]
  rules : Rules types.S types.W
  handler : types.Handler

attribute [instance] Implementation.symbols Implementation.envOps Implementation.stackOps

namespace Implementation

variable (I : Implementation)

abbrev lists := Carriers.lists I.types.S I.types.D I.types.P I.types.W

def dispatch (c : I.types.Config) : Dispatch I.types := Forsp.dispatch I.rules c

def run (n : Nat) (c : I.types.Config) : I.types.Result := Forsp.run I.rules I.handler n c

/-- Load a portable configuration and observe the result of concrete execution. -/
def execute (n : Nat) (c : I.lists.Config) : I.lists.Result :=
  (I.run n c.load).view id

/-- Resume a live observation. Terminal observations are absorbing. -/
def advance (n : Nat) : I.lists.Result → I.lists.Result
  | .more c => I.execute n c
  | u => u

end Implementation

/-- Lawful storage and agreement on each primitive's action and returned store. -/
structure LawfulImplementation where
  machine : Implementation
  portable : machine.lists.Handler
  [envLaw : LawfulEnv machine.types.S machine.types.Value machine.types.E]
  [stackLaw : LawfulStack machine.types.Value machine.types.K]
  agrees : Implements machine.handler portable

attribute [instance] LawfulImplementation.envLaw LawfulImplementation.stackLaw

/-- An arbitrary list specification. No totality or determinism is assumed. -/
structure Model where
  S : Type
  D : Type
  P : Type
  W : Type
  [symbols : DecidableEq S]
  rules : Rules S W
  spec : PrimSpec S D P W

attribute [instance] Model.symbols

namespace Model

abbrev types (A : Model) := Carriers.lists A.S A.D A.P A.W

/-- A morphism preserves every source reply and lifts every target reply
at mapped inputs. The map may identify different outcomes. -/
structure Hom (A B : Model) where
  map : Map A.S A.D A.P A.W B.S B.D B.P B.W
  respects : map.Respects A.rules B.rules
  preserves : map.Preserves A.spec B.spec
  lifts : map.Lifts A.spec B.spec

end Model

namespace LawfulImplementation

/-- Forget the concrete representation and interpret the handler by its graph. -/
abbrev model (I : LawfulImplementation) : Model :=
  ⟨I.machine.types.S, I.machine.types.D, I.machine.types.P, I.machine.types.W,
    I.machine.rules, graph I.portable⟩

/-- Implementations are compared on their observable behavior. -/
abbrev Hom (I J : LawfulImplementation) := Model.Hom I.model J.model

end LawfulImplementation
end Silmaril.Calculi.Forsp
