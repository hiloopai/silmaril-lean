module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Read
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Read

/-! # Exact syntax correspondence at the single-packet interfaces -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed

open Silmaril.MLIR

variable {O : Pure.OpSignature} {Γ R : Ctx} {k : Kind}

@[simp] theorem decode_quote (c : Block O Γ k) : decode (quote c) = c :=
  Proofs.decode_quote c

@[simp] theorem quote_decode (t : Body O (Γ, k)) : quote (decode t) = t :=
  Proofs.quote_decode t

/-- All raw indexed terms of this generated signature at the indicated
interface are accounted for. No image predicate or quotient is needed. -/
def bodies : Block O Γ k ≃ Body O (Γ, k) := ⟨quote, decode, decode_quote, quote_decode⟩

@[simp] theorem decode_observe (c : Block O Γ (.yield R)) : decodeObserved (observe c) = c :=
  decode_quote c

@[simp] theorem observe_decode (t : Observed O Γ R) : observe (decodeObserved t) = t :=
  Proofs.observe_decode t

def programs : Block O Γ (.yield R) ≃ Observed O Γ R :=
  ⟨observe, decodeObserved, decode_observe, observe_decode⟩

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed
