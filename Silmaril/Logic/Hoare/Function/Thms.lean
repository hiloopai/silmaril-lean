module

public import Silmaril.Logic.Hoare.Function.Transport

/-!
# Callable functions in typed Hoare logic

`Rules` works with abstract assertions. `Boundary` constructs the
convention for interpreted fragments, with exact lowering and lifting
laws. For compositional interpretations the following equations
compute a call's behavior and propagate a caller's postcondition.
See `docs/ssa/functions.md`.
-/

public section

namespace Silmaril.Logic.Hoare.Function

open Typed
open Fragment.Algebra (out)

variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K}
  (A : Algebra F P abi) (M : Fragment.Interpretation P) [Fragment.Compositional M]
  {i : F.Input} {o : F.Output} (f : F.Code i o)

theorem eval_realize (x : M.Entry (A.src i)) :
    M.eval (realize A f) x = (M.eval (A.plan f).entry x).andThen
      (fun y => (M.eval (A.plan f).body y).andThen (M.eval (A.plan f).exit)) := by
  rw [realize, Plan.code, Fragment.Compositional.seq,
    funext (Fragment.Compositional.seq (M := M) (A.plan f).body (A.plan f).exit)]

variable {t : P.Output} (next : P.Code (A.resume o) t) (Q : M.Post (A.src i) t)

/-- These two equations describe the *fragment*. An ABI check is
additional: a continuation could otherwise mask a malformed return. -/
theorem wlp_callThen :
    wlp M.logic (callThen A f next) Q = wlp M.logic (realize A f) (M.before next False True Q) :=
  M.wlp_seq _ _ _

theorem wp_callThen :
    wp M.logic (callThen A f next) Q = wp M.logic (realize A f) (M.before next False False Q) :=
  M.wp_seq _ _ _

end Silmaril.Logic.Hoare.Function
