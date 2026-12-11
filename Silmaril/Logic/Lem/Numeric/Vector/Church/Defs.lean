module

public import Silmaril.Logic.Lem.Classes.Passing.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Basis
public import Silmaril.Logic.Lem.Numeric.Vector.Defs

/-! # Vector operations using only typed lambdas and application

At width w a selector takes w elements in order. A vector passes its
coordinates to a selector. At width zero the vector is the identity.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
open Core
open Indreln.Binders (inner)

abbrev pure : Fragment := (Elaboration.Basis.empty TypeModel.unit).frag
abbrev noGlobals (T : TypeModel) : @Model T pure := (Elaboration.Basis.empty T).reference

variable {n d : Nat} {Γ : Ctx n d} (a : Core.Ty n) (w : Nat)

abbrev items : Ctx n w := fun _ => a
abbrev selector := Core.Ty.arrows (items a w) a
abbrev code := Core.Ty.arr (selector a w) a

def project (i : Fin w) : Term pure Γ (selector a w) :=
  Classes.abstractArgs (items a w) ((inner Γ (items a w)).var i)

def empty : Term pure Γ (code a 0) :=
  .lam (.var 0)

/-- Feed the first argument to the selector, then let the old vector
supply the tail. -/
def cons : Term pure Γ (.arr a (.arr (code a w) (code a (w+1)))) :=
  .lam (.lam (.lam (.app (.var 1) (.app (.var 0) (.var 2)))))

/-- Supply a whole literal in source order. Move each operand past the new selector. -/
def literal (ts : Fin w → Term pure Γ a) : Term pure Γ (code a w) :=
  .lam (Term.apps (as := items a w) (.var 0) fun i => Indreln.Binders.rename (fun j => ⟨j.succ, rfl⟩) (ts i))

def get (i : Fin w) : Term pure Γ (.arr (code a w) a) :=
  .lam (.app (.var 0) (project a w i))

/-- A map of finite positions implements a gather, including a bounded slice. -/
def gather (k : Nat) (f : Fin k → Fin w) : Term pure Γ (.arr (code a w) (code a k)) :=
  .lam (literal a k fun i => .app (.var 0) (project a w (f i)))

/-- Compose the two operations in the object language. -/
def getGather {k : Nat} (f : Fin k → Fin w) (i : Fin k) : Term pure Γ (.arr (code a w) a) :=
  .lam (.app (get a k i) (.app (gather a w k f) (.var 0)))

variable {T : TypeModel} (δ : TyEnv n)

def encode (xs : Fin w → @Val _ T δ a) : @Val _ T δ (code a w) :=
  letI := T; fun f => Curried.uncurry δ (items a w) a f xs

def decode (v : @Val _ T δ (code a w)) : Fin w → @Val _ T δ a :=
  letI := T; fun i => v (Curried.curry δ (items a w) a fun xs => xs i)

end Silmaril.Logic.Lem.Numeric.Vector.Church
