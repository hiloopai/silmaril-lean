module

public import Silmaril.Logic.Lem.Datatype.Operators.Defs

/-! # Identity of a generated datatype operator within one group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Group
open Core

/-- Operation identity within a branch. Even at the same type, a packed
selector and a field getter are distinct primitives. -/
inductive Action where
  | ctor | literal | make | test | select
  | get (slot : Nat) | set (slot : Nat)
  deriving DecidableEq

variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {i : H.Index} {c : G.Tag i}

variable {n k : Nat} {r : Ty n} {ts : Fin k → Ty n}

def methodAction : {a : Ty n} → Method r ts a → Action
  | _, .ctor => .ctor
  | _, .literal _ => .literal
  | _, .make => .make
  | _, .test => .test
  | _, .select => .select
  | _, .get j => .get j.val
  | _, .set j => .set j.val

theorem methodAction_inj {a b : Ty n} {x : Method r ts a} {y : Method r ts b}
    (h : methodAction x = methodAction y) : HEq x y := by
  cases x <;> cases y <;> simp [methodAction] at h <;> try rfl
  all_goals cases Fin.ext h; rfl

abbrev Op.action {a : Ty H.params} (o : G.Op ν i c a) := methodAction o

theorem Op.action_inj {a b : Ty H.params} {x : G.Op ν i c a} {y : G.Op ν i c b}
    (h : x.action = y.action) : HEq x y := methodAction_inj h

/-- Numeric instance, group member, constructor and operation in declaration order. -/
def Sym.code : {s : Scheme} → G.Sym s → List Nat × Nat × Nat × Action
  | _, .op sizes member tag o => (List.ofFn sizes, member.val, tag.val, o.action)

end Silmaril.Logic.Lem.Datatype.Group
