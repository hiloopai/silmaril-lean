module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.WrapperEntry

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
open Core Core.Dynamics

/-- The reachable load memory differs from entry memory only in diagnostics. -/
theorem Shape.loadMemory_shape (s : Shape) (m : Mem.Concrete.State) :
    s.loadMemory m = {m with currentLocation := (s.loadMemory m).currentLocation} := by
  let l := (s.loadMemory m).currentLocation
  exact (SeqReach.focusMemory_shape s.load.loadAnn _).trans
    (congrArg (fun mem : Mem.Concrete.State => {mem with currentLocation := l})
      (SeqReach.focusMemory_shape s.load.pureAnn m))

/-- The selected entry focuses the actual lvalue and load annotations, then
reaches the genuine load application under the installed label table. -/
theorem entryToLoad (s : Shape) (file : Program) (fallback : Labels) (env : Env)
    (caller : List Frame) (m : Mem.Concrete.State) (ptr : Mem.Concrete.Pointer)
    (global : env.lookup s.load.globalRef = some (.object (.pointer ptr)))
    (pointerKey : s.load.binder.key = s.load.pointer.key) :
    SeqReach.Reaches file fallback (s.entryState env caller m)
      (s.loadState env caller (s.loadMemory m) ptr) :=
  EntryProofs.entryToLoad s file fallback env caller m ptr global pointerKey

/-- The checked preparation supplies both premises of the lexical entry path. -/
theorem Prepared.entryToLoad {typed : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Prepared typed converter fn o env) (file : Program) (fallback : Labels)
    (caller : List Frame) (m : Mem.Concrete.State) :
    let original := entryEnv p.inner.global env
    SeqReach.Reaches file fallback (p.shape.entryState original caller m)
      (p.shape.loadState original caller (p.shape.loadMemory m) p.pointer) :=
  EntryProofs.preparedEntryToLoad p file fallback caller m

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
