module

public import Silmaril.Logic.Smt.SExpr.Defs

/-! A Boolean frontier for the race-free tracked VC installation. A reference
is an index into one shared receipt-local table, not a Z3 allocation ID. Opaque
nodes retain identity and sort only; they have no portable interpretation. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC

open Silmaril.Logic.Smt

inductive BoolTerm where
  | opaque | trackerConst
  | conj (args : List Nat)
  | neg (arg : Nat)
  | implies (tracker payload : Nat)
  deriving BEq

structure Capture where
  base : List Nat
  postPop : List Nat
  postTrack : List Nat
  body : List Nat
  memory : List Nat
  slot : Nat
  conjunction : Nat
  negation : Nat
  payload : Nat
  tracker : Nat
  installed : Nat
  terms : Array BoolTerm

def nat : SE → Option Nat
  | .atom s => s.toNat?
  | _ => none

def term : SE → Option BoolTerm
  | .list [.atom "bool", .atom "opaque"] => some .opaque
  | .list [.atom "bool", .atom "tracker-const"] => some .trackerConst
  | .list [.atom "bool", .atom "and", .list args] => .conj <$> args.mapM nat
  | .list [.atom "bool", .atom "not", x] => .neg <$> nat x
  | .list [.atom "bool", .atom "implies", t, p] => return .implies (← nat t) (← nat p)
  | _ => none

def decodeForm (form : SE) : Option Capture := do
    let .list [.atom "post-pop-vc-slice-v1",
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "base", .list base], .list [.atom "post-pop", .list post],
      .list [.atom "post-track", .list after], .list [.atom "body", .list body],
      .list [.atom "memory", .list mem], .list [.atom "install", i,c,n,p,t,r],
      .list [.atom "terms", .list ts]] := form | none
    return ⟨← base.mapM nat, ← post.mapM nat, ← after.mapM nat, ← body.mapM nat, ← mem.mapM nat,
      ← nat i, ← nat c, ← nat n, ← nat p, ← nat t, ← nat r, (← ts.mapM term).toArray⟩

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 64 * 1024 then none else
    let some [form] := readForms input.toUTF8.data.toList | none
    decodeForm form

/-- Checks identity and immediate syntax only. In particular the observed
simplified payload is opaque, not asserted to be equivalent to the negation.
Requiring opaque operands makes the exposed Boolean graph acyclic. -/
def check (c : Capture) : Bool :=
  let get := fun i => c.terms[i]?
  let vcs := c.body ++ c.memory
  c.postPop == c.base && c.slot == c.postPop.length &&
  c.postTrack == c.postPop ++ [c.installed] &&
  (c.base ++ vcs ++ [c.payload]).all (fun i => get i == some .opaque) &&
  get c.conjunction == some (.conj vcs) &&
  get c.negation == some (.neg c.conjunction) &&
  get c.tracker == some .trackerConst &&
  get c.installed == some (.implies c.tracker c.payload)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC
