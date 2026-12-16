module

public import Silmaril.SSA.Krishnaswami.EEC.Syntax.Thms

/-!
# Functions into linear maps in Neel Krishnaswami's EEC†

New derived terms for `notes/lambda-iter-and-eec.md` §7 item 5.
The signature, stoups and primitive constructors are those of `ssa-v2`.
See `NOTICES/KrishnaswamiSSA` for attribution and the revision.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Native

open _root_.SSA (Sig)
open _root_.SSA.EEC

/-- A function from values of type A to linear maps P ⊸ Q. -/
abbrev Fun {B : Type} (A : VTy B) (P Q : CTy B) : VTy B := .lolli P (.arr A Q)

variable {S : Sig} {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base}

/-- Abstract both the parameter and the stoup. -/
def close (t : Cmp S (A :: Γ) (some P) Q) : Val S Γ (Fun A P Q) := .llam (.lam t)

/-- Run a stored procedure, threading the caller's stoup through its argument. -/
def call (k : Val S Γ (Fun A P Q)) (v : Val S Γ A) (t : Cmp S Γ Δ P) : Cmp S Γ Δ Q :=
  .app (.lapp k t) v

def lam (v : Val S (A :: Γ) (.lolli P Q)) : Val S Γ (Fun A P Q) :=
  close (.lapp v .stoup)

def app (k : Val S Γ (Fun A P Q)) (v : Val S Γ A) : Val S Γ (.lolli P Q) :=
  .llam (call k v .stoup)

/-- Package the label-side primitive as a value with an explicit continuation slot. -/
def labelOp (f : S.EOp) :
    Val S Γ (Fun (ofTy (S.esrc f)) (.arr (ofTy (S.etrg f)) .ans) .ans) :=
  close (.opl f (.var .z) .stoup)

/-- The independent direct-side primitive, with the unit stoup discharged. -/
def directOp (f : S.EOp) : Val S Γ (Fun (ofTy (S.esrc f)) .one (.F (ofTy (S.etrg f)))) :=
  close (.letstar .stoup (.opd f (.var .z)))

end Silmaril.SSA.HigherEEC.Native
