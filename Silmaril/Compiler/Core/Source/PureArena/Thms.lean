module

public import Silmaril.Compiler.Core.Source.PureArena.Defs
import Silmaril.Proofs.Compiler.Core.PureArena.Soundness
import Silmaril.Cerberus.Core.MemoryTrace.Thms

@[expose] public section
namespace Silmaril.Compile.Core.PureArena

open Silmaril.Cerberus Core Dynamics
open Core.PureEval Interleave

variable (file : Program) (tags : Mem.Concrete.Tags)

/-- Pure evaluation has an empty memory-event trace over the supplied frames. -/
theorem localTraceSound {env : Env} {x : PE ⊕ List PE} {y : Val ⊕ List Val}
    (h : Eval file tags env x y) : TraceSound file tags env x y :=
  Proofs.Compiler.Core.PureArena.Soundness.localTraceSound file tags h

/-- Forget the labels of the local derivation at call flag `false`. -/
theorem localSound {env : Env} {x : PE ⊕ List PE} {y : Val ⊕ List Val}
    (h : Eval file tags env x y) : Sound file tags env x y := by
  have trace := localTraceSound file tags h
  cases x <;> cases y
  · exact fun labels k m ht => (trace labels k m ht).forget
  · trivial
  · trivial
  · exact fun labels op acc k m ht => (trace labels op acc k m ht).forget

end Silmaril.Compile.Core.PureArena
