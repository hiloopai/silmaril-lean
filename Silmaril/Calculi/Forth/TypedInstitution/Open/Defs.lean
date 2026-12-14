module

public import Silmaril.Calculi.Forth.TypedInstitution.Erasure.Thms
public import Silmaril.Calculi.Forth.Typed.Open.Thms
public import Silmaril.Calculi.Forth.Institution.Open.Thms

/-! # Typed Forth with a world and a possibly partial primitive relation -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory
open Typed (Shape)

/-- Every possible reply meets the contract. Calls can be recursive,
and a primitive can have no admissible reply. -/
structure OpenSystem (T : Type) where
  system : Institution.System
  typing : Typed.Spec system.sig.Atom system.sig.Op T
  calls : Typed.Signatures system.sig.Name T
  policy : Typed.Open.Policy system.sig.Atom system.World
  checked : Typed.DictTyped typing calls system.rules.dict
  preserves : Typed.Open.Preserves typing policy system.spec

namespace OpenSystem

variable {T : Type} (d : OpenSystem T) {i o : Shape T}

def sig : Signature T := ⟨d.system.sig, d.typing, d.calls, d.system.rules.dict⟩

/-- Successful stores fit the shape. Faults have a shape-independent
postcondition, so the same fault can propagate across every endpoint. -/
abbrev ReplyAt (i : Shape T) := {r : d.system.Reply // Typed.Open.ReplyOK d.typing d.policy i r}

def obj (i : Shape T) : RelCat := d.ReplyAt i

def ambient : Programs .general d.sig ⥤ RelCat :=
  erase .general d.sig ⋙ Institution.relationalSemantics d.system.sig d.system.rules d.system.spec

/-- Restrict powerset iteration to the indicated source and target. -/
def eval (a : Arrow .general d.sig i o) : d.obj i ⟶ d.obj o :=
  .ofRel {xy | (xy.1.val, xy.2.val) ∈ (d.ambient.map a.hom).rel}

def embed (i : Shape T) : d.obj i ⟶ d.ambient.obj ⟨i⟩ :=
  .ofRel {xy | xy.1.val = xy.2}

/-- Keep the system component of each typed target. -/
def onSystem (T : Type) (B : Institution.Observation Institution.System.sig) :
    RawObservation (sig (T := T)) where
  Result d := B.Result d.system
  behavior d := B.behavior d.system

def raw (T : Type) := onSystem T Institution.finite

def legal (T : Type) (d : OpenSystem T) (i : Shape T) (io : (raw T).Result d) : Prop :=
  Typed.Open.StoreOK d.typing d.policy i io.1

/-- Retain every terminal reply from legal live inputs, including the
exact store on failure. The output is not filtered. -/
def operational (T : Type) : Observation .general (sig (T := T)) :=
  Erasure.guarded (raw T) .general (legal T)

/-- Observe finite returns of the open tree under the given primitive relation. -/
def returns (T : Type) : Observation .general (sig (T := T)) :=
  Erasure.guarded (onSystem T Institution.treeFinite) .general (legal T)

/-- Also distinguish possible blocking and divergence. -/
def paths (T : Type) : Observation .general (sig (T := T)) :=
  Erasure.guarded (onSystem T Institution.paths) .general
    (fun d i io => Typed.Open.StoreOK d.typing d.policy i io.1)

def treePaths (T : Type) : Observation .general (sig (T := T)) :=
  Erasure.guarded (onSystem T Institution.treePaths) .general
    (fun d i io => Typed.Open.StoreOK d.typing d.policy i io.1)

/-- Legal initial replies only. Subsequent request continuations range
over every reply, including those excluded by the primitive contract. -/
def traces (T : Type) : Observation .general (sig (T := T)) :=
  Erasure.guarded (onSystem T Institution.openTraces) .general
    (fun d i io => Typed.Open.ReplyOK d.typing d.policy i io.1)

end OpenSystem
end Silmaril.Calculi.Forth.TypedInstitution
