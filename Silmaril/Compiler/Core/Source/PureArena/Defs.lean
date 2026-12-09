module

public import Silmaril.Compiler.Core.Source.PureEval.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.Defs

@[expose] public section
namespace Silmaril.Compile.Core.PureArena

open Silmaril.Cerberus Core Dynamics
open Core.PureEval Interleave

variable (file : Program) (tags : Mem.Concrete.Tags)

def Sound (env : Env) : PE ⊕ List PE → Val ⊕ List Val → Prop
  | .inl p, .inl v => ∀ labels k m, tagsOf file m = tags →
      LocalReaches file labels false ⟨.pureExpr p env,k,m⟩ ⟨.value v,k,m⟩
  | .inr ps, .inr vs => ∀ labels op acc k m, tagsOf file m = tags →
      LocalReaches file labels false (argState op acc ps env k m) ⟨.apply op (acc ++ vs),k,m⟩
  | _, _ => True

def TraceSound (env : Env) : PE ⊕ List PE → Val ⊕ List Val → Prop
  | .inl p, .inl v => ∀ labels k m, tagsOf file m = tags →
      MemoryTrace.Local file labels false ⟨.pureExpr p env,k,m⟩ [] ⟨.value v,k,m⟩
  | .inr ps, .inr vs => ∀ labels op acc k m, tagsOf file m = tags →
      MemoryTrace.Local file labels false (argState op acc ps env k m) [] ⟨.apply op (acc ++ vs),k,m⟩
  | _, _ => True

end Silmaril.Compile.Core.PureArena
