module

public import Silmaril.Machine.BNIL.Ninja.Defs

@[expose] public section

namespace Silmaril.Machine.BNIL.Ninja

def Routine.scratch (fn : Routine) (i : Nat) : Bool :=
  (fn.names[i]?.getD "").startsWith "$load"

def Scalar.pureSafe (scratch : Nat → Bool) (locals : Nat) (e : Scalar) : Bool :=
  e.safe scratch locals && e.loads.isEmpty

def Exit.safe (scratch : Nat → Bool) (locals : Nat) : Exit → Bool
  | .jump _ => true
  | .branch e .. | .ret e => e.pureSafe scratch locals
  | .retPop dst => !scratch dst && dst < locals
  | .tail _ args => args.all (Scalar.pureSafe scratch locals)

def Basic.safe (fn : Routine) (b : Basic) : Bool :=
  phisSafe fn.scratch fn.names.size b.phis &&
    bodySafe fn.scratch fn.names.size b.body && b.exit.safe fn.scratch fn.names.size

def Routine.safe (fn : Routine) : Bool :=
  fn.params.all (fun i => !fn.scratch i && i < fn.names.size) &&
    fn.blocks.all (Basic.safe fn)

def Lift.safe (src : Lift) : Bool := src.functions.all Routine.safe

/-- The certificate checks the whole output tree, including all inserted
    loads, slot numbers, phi edges, block order and direct call targets. -/
def Exit.emit : Exit → Term
  | .jump dst => .br dst
  | .branch cond yes no => .condBr cond.expr yes no
  | .ret value => .ret value.expr
  | .retPop rax => .ret (.var 32 rax)
  | .tail target args => .tailCall target (args.map Scalar.expr)

def Basic.emit (b : Basic) : Block := ⟨b.label, b.phis, emitBody b.body, b.exit.emit⟩

def Routine.emit (fn : Routine) : Function :=
  ⟨fn.params, fn.names.size, fn.blocks.map Basic.emit⟩

def Lift.emit (src : Lift) : Program := ⟨src.functions.map Routine.emit⟩

end Silmaril.Machine.BNIL.Ninja
