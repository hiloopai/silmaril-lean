module

public import Silmaril.Compiler.Core.Source.PureArena.Defs
import Silmaril.Proofs.Compiler.Core.PureArena.Soundness

@[expose] public section
namespace Silmaril.Compile.Core.PureArena

open Silmaril.Cerberus Core Dynamics
open Core.PureEval Interleave

variable (file : Program) (tags : Mem.Concrete.Tags)

/-- The pure Core derivation runs above arbitrary raw arena frames without
performing a memory step. The local call flag here is explicitly `false`. -/
theorem localSound {env : Env} {x : PE ⊕ List PE} {y : Val ⊕ List Val}
    (h : Eval file tags env x y) : Sound file tags env x y

 :=
  Silmaril.Proofs.Compiler.Core.PureArena.Soundness.localSound file tags h

end Silmaril.Compile.Core.PureArena
