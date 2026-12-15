module

public import Silmaril.Calculi.SSABridge.Regions.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms

/-!
# Effectful signatures for Neel Krishnaswami's λ_iter

An existing native typed opcode family can be used as the effectful
instructions of a source signature. No primitive purity or commutation
equations are assumed. This adapter is new Silmaril work.
-/

@[expose] public section

namespace Silmaril.Calculi.EffectSignature

open SSABridge

variable {B Φ : Type}

/-- Keep the native carrier and input/output types. -/
abbrev signature (types : HasTy Φ (Ty B)) : SSA.Sig where
  Base := B
  POp := Empty
  EOp := Φ
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc p := sourceType (types.src p)
  etrg p := sourceType (types.trg p)

variable (types : HasTy Φ (Ty B))

def inject (p : Φ) : Op (signature types) := .imp p

def forget : Op (signature types) → Φ
  | .imp p => p
  | .pure p => Empty.elim p

/-- Intrinsic source code with exactly the native input and output types. -/
abbrev Code (Γ : List (Ty B)) (A : Ty B) :=
  SSA.Tm (signature types) .imp (Γ.map sourceType) (sourceType A)

/-- Evaluate the source term through the existing LetIter translation.
Use the native instruction semantics and the in-scope positions of the
native environment. -/
def Eval {Γ : List (Ty B)} {A : Ty B} {α σ : Type}
    (instr : Φ → Isotope.Value α → σ → Isotope.Value α → σ → Prop)
    (env : Isotope.LambdaSSA.Semantics.Env α) (a : Code types Γ A)
    (s : σ) (v : Isotope.Value α) (s' : σ) : Prop :=
  Isotope.LetIter.Semantics.Eval (fun p => instr (forget types p)) Empty.elim
    (fun i => env i.val) (toIter a) s v s'

end Silmaril.Calculi.EffectSignature
