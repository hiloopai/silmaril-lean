module

public import Silmaril.Logic.HOL4.Syntax.Defs

/-! # Saturating a sorted HOL type operator in declaration order -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core.ToHOL

variable {S : HOL.Signature}

def applyArgs : (k : Nat) → HOL.Fam S (HOL4.kind k) → (Fin k → HOL.Ty S) → HOL.Ty S
  | 0, f, _ => f
  | k + 1, f, xs => applyArgs k (.tyApp f (xs 0)) (fun i => xs i.succ)

def curry : (k : Nat) → ((Fin k → HOL.Pointed) → HOL.Pointed) → HOL.DenoteKind (HOL4.kind k)
  | 0, f => f Fin.elim0
  | k + 1, f => fun a => curry k (fun xs => f (Fin.cases a xs))

end Silmaril.Logic.Lem.Core.ToHOL
