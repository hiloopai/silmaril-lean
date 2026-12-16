module

public import Silmaril.SSA.HavocDerivations.Response.Thms

/-!
# Response tests for Neel Krishnaswami's concurrent equations §4.8

New Silmaril examples using the original *ssa-v2* calculus at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.HavocIndependence

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The newest two variables can be reset. The oldest is the action's address. -/
abbrev Γ : Ctx sig := [.base .loc, .base .loc, .base .loc]
abbrev x : Tm sig .pure Γ (.base .loc) := .var .z
abbrev z : Tm sig .pure Γ (.base .loc) := .var (.s .z)
abbrev y : Tm sig .pure Γ (.base .loc) := .var (.s (.s .z))

inductive Size where
  | one
  | two

def part : Size → Assn (model 𝔸) Γ
  | .one => ptAny x
  | .two => (ptAny x).star (ptAny z)

inductive Instruction where
  | choice
  | write
  | free

def Instruction.code : Instruction → SEOp
  | .choice => .ch
  | .write => .write
  | .free => .free

def Instruction.arg : (a : Instruction) → Tm sig .pure Γ (sig.esrc a.code)
  | .choice => .unit
  | .write => .pair y (numT 1)
  | .free => y

def Instruction.ghost : (a : Instruction) → Tm sig .pure Γ ((specs 𝔸).sp a.code).G
  | .choice | .write | .free => .unit

/-- In particular every write in this test changes 0 to 1. -/
def initial : Instruction → Assn (model 𝔸) Γ
  | .choice => .emp
  | .write | .free => pt y (numT 0)

def entry (n : Size) (a : Instruction) : CAssn (thr 𝔸) Γ :=
  liftA (thr 𝔸) ((part n).star (initial a))

def exit (n : Size) (a : Instruction) : LTyR (thr 𝔸).parts Γ (.arr (sig.etrg a.code)) :=
  resultType (part n) a.code a.arg a.ghost

/-- The exit receives the actual primitive response. -/
def program (n : Size) (a : Instruction) (p : Placement) :
    CTm (thr 𝔸) Γ (.arr (sig.etrg a.code)) .reg :=
  p.region (part n) a.code a.arg (response (sig.etrg a.code))

end SSA.HavocIndependence
