module

public import Silmaril.SSA.BaseInsertion.Signature.Defs

/-!
# Redirect only the user action

Adapts Silmaril's `BaseStructure.Weakening` to Neel Krishnaswami's
base calculus with an additional instruction. Built-in heap operations
and the isolated threads in `par` are unchanged.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature

open Nom Ref SepAlg BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Change the argument only at the opaque allocator. -/
def input (x : Var Γ loc) :
    (f : Op) → Tm sig .pure Γ (sig.esrc f) → Tm sig .pure Γ (sig.esrc f)
  | .reserve, _ => ptr x
  | .builtin _, v => v

/-- Redirect every call in the current thread. A parallel fork keeps both child threads intact. -/
def redirect : {Γ : Ctx sig} → {l : sig.LTy} → {P : sig.CTy} →
    Var Γ (.base .loc) → RTm (model N) Γ l P → RTm (model N) Γ l P
  | _, _, _, _, .stoup => .stoup
  | _, _, _, x, .fst t => .fst (redirect x t)
  | _, _, _, x, .snd t => .snd (redirect x t)
  | _, _, _, x, .pair t s => .pair (redirect x t) (redirect x s)
  | _, _, _, _, .top => .top
  | _, _, _, x, .lam r => .lam (redirect (.s x) r)
  | _, _, _, x, .fix s t => .fix (redirect x s) (redirect x t)
  | _, _, _, x, .app t v => .app (redirect x t) v
  | _, _, _, x, .let_ v r => .let_ v (redirect (.s x) r)
  | _, _, _, x, .op f v r => .op f (input x f v) (redirect (.s x) r)
  | _, _, _, x, .letpair v r => .letpair v (redirect (.s (.s x)) r)
  | _, _, _, x, .case v r s => .case v (redirect (.s x) r) (redirect (.s x) s)
  | _, _, _, _, .abort v => .abort v
  | _, _, _, x, .slet t u => .slet (redirect x t) (redirect x u)
  | _, _, _, x, .inhale A P r => .inhale A P (redirect (.s x) r)
  | _, _, _, x, .exhale A P r => .exhale A P (redirect (.s x) r)
  | _, _, _, x, .observe A P r => .observe A P (redirect (.s x) r)
  | _, _, _, x, .new r => .new (redirect (.s x) r)
  | _, _, _, x, .par r s t => .par r s (redirect (.s (.s x)) t)

/-- Redirect the terms of one judgment without changing its assertions, mode or effects. -/
def redirected (j : Judg (model N) (effects N)) :
    Var (ctx j) (.base .loc) → Judg (model N) (effects N) :=
  match j with
  | .reg m L r P ε => fun x => .reg m L (redirect x r) P ε
  | .lab m L t M => fun x => .lab m L (redirect x t) M
  | .eqReg L r s P => fun x => .eqReg L (redirect x r) (redirect x s) P
  | .eqLab L t u M => fun x => .eqLab L (redirect x t) (redirect x u) M

end SSA.BaseInsertion.Signature
