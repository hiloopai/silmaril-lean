module

public import Silmaril.Elf.Link.Storeld.Example.Defs
public import Silmaril.Elf.Link.Storeld.Example.Counter.Thms
public import Silmaril.Elf.Link.Storeld.Example.Leaf.Thms
public import Silmaril.Elf.Link.Storeld.Example.Root.Thms
import Silmaril.Proofs.Elf.Link.Storeld.Example.Closure

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.X86
open Silmaril.Machine.Execution (run)

theorem closure_valid : closure.Valid :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.closure_valid

/-- The loaded program returns 7 and increments the counter from its initial
file value of zero. The result is a concrete Open9 run across both imports. -/
theorem execution {s : PState} (loaded : StoreldLoaded closure s.m)
    (pc : s.m.core.rip = rootBase + BitVec.ofNat 64 codeOffset) (stack : stackReady s) :
    ∃ n t, run Open9.step n s.m = some t.m ∧ returnedSeven t ∧ counterValue t = some 1 ∧
      StoreldResident closure t.m ∧ (closure.separation components).Inv t :=
  Silmaril.Proofs.Elf.Link.Storeld.Example.execution loaded pc stack

end Silmaril.Elf.Link.Storeld.Example
