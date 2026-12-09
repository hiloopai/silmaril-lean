module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition.Defs

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition

open Core.Closure (Value)
open Core.Closure.Executor (CodeTable)
open Core.Module.Functions (Session TopFunction)

public theorem evaluate_after_reads (operations : Operations (EStateM Stop Reached))
    (decorators : List Operand) (before after : Reached) (saved : List (String × Option Value))
    (selected : collect operations decorators [] before = .ok saved after) :
    evaluate operations decorators before =
      ((operations.make : EStateM Stop Reached Value) >>= fun target =>
        saved.foldlM (fun value (name, callee) => operations.call name callee [value]) target) after := by
  simp only [evaluate, bind, EStateM.bind, selected]

public theorem evaluate_read_failure (operations : Operations (EStateM Stop Reached))
    (decorators : List Operand) (before after : Reached) (stop : Stop)
    (failed : collect operations decorators [] before = .error stop after) :
    evaluate operations decorators before = .error stop after := by
  simp only [evaluate, bind, EStateM.bind, failed]

public theorem evaluate_construct_failure (operations : Operations (EStateM Stop Reached))
    (decorators : List Operand) (before afterReads afterMake : Reached) (saved : List (String × Option Value)) (stop : Stop)
    (selected : collect operations decorators [] before = .ok saved afterReads)
    (failed : operations.make afterReads = .error stop afterMake) :
    evaluate operations decorators before = .error stop afterMake := by
  simp only [evaluate, bind, EStateM.bind, selected, failed]

public theorem collect_two_names (operations : Operations (EStateM Stop Reached))
    (outer inner : String) (first second : Option Value) (before middle after : Reached)
    (readOuter : operations.read outer before = .ok first middle)
    (readInner : operations.read inner middle = .ok second after) :
    collect operations [.name outer, .name inner] [] before = .ok [(inner, second), (outer, first)] after := by
  simp only [collect, bind, EStateM.bind, pure, EStateM.pure, readOuter, readInner]

public theorem apply_inner_failure (operations : Operations (EStateM Stop Reached)) (target : Value) (outer inner : Option Value)
    (i o : String) (before after : Reached) (stop : Stop)
    (failed : operations.call i inner [target] before = .error stop after) :
    ([(i, inner), (o, outer)].foldlM (fun value (name, callee) => operations.call name callee [value]) target) before =
      .error stop after := by
  simp only [List.foldlM, bind, EStateM.bind, failed]

public theorem construct_resolve_failure (table : CodeTable) (target : TopFunction) (reached : Reached)
    (fault : Core.Closure.Dispatch.Failure) (unresolved : Core.Closure.Dispatch.resolve table target.ref = .error fault) :
    construct table target none reached = .error (.construction fault) reached := by
  simp [construct, unresolved]

public theorem invoke_integer_failure (runner : Runner) (session : Session) (fuel : Nat) (name : String)
    (n : Int) (arguments : List Value) (before : Reached) :
    invoke runner session fuel name (.int n) arguments before = .error (.preparation (.defined .notCallable)) before := rfl

/-- Native wrapping changes only the heap, not the entry/resumption trace
or the settled linked-call receipts. -/
public theorem invoke_classMethod_function (runner : Runner) (session : Session) (fuel : Nat) (name : String)
    (fn : Core.Closure.Function) (before : Reached) :
    let wrapped : Value := .classMethod ⟨⟨before.heap.next⟩, fn⟩
    invoke runner session fuel name (.stockBuiltin .classMethod) [.function fn] before =
      .ok wrapped { before with heap := (before.heap.allocate wrapped).2 } := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition
