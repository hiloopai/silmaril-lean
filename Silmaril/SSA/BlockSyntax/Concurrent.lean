module

public import Silmaril.SSA.BlockSyntax.Defs
public import Silmaril.SSA.Krishnaswami.Conc.Term.Thms

/-!
# Single-exit regions of Neel Krishnaswami's concurrent calculus

These builders construct native CTm syntax. In particular, a zero-result
operation still wraps its continuation in a thread or lock node.
-/

@[expose] public section

namespace Silmaril.SSA.BlockSyntax.Concurrent

open _root_.SSA SSA.Nom SSA.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Yield applies the distinguished exit label to the supplied value. -/
abbrev backend (T : ThrModel I) : Backend where
  Ty := S.Ty
  Ref := Var
  Code Γ R := CTm T Γ (.arr R) .reg
  first := .z
  older := .s
  yield x := .app .stoup (.var x)

variable {T : ThrModel I} {Γ : Ctx S} {A R : S.Ty}

def pop (f : S.POp) (x : Var Γ (S.psrc f)) : (backend T).Op Γ [S.ptrg f] R :=
  CTm.let_ (.pop f (.var x))

def eop (f : S.EOp) (x : Var Γ (S.esrc f)) : (backend T).Op Γ [S.etrg f] R :=
  CTm.op f (.var x)

/-- The child has its own unit exit and captures the parent's context. -/
def fork (P Q : FmlIn T Γ) (child : CTm T Γ (.arr .unit) .reg) :
    (backend T).Op Γ [.base T.tid] R :=
  CTm.fork P Q child

def join (x : Var Γ (.base T.tid)) : (backend T).Op Γ [] R := CTm.join (.var x)

def detach (x : Var Γ (.base T.tid)) : (backend T).Op Γ [] R := CTm.detach (.var x)

def newlock (P : FmlIn T Γ) : (backend T).Op Γ [.base T.lck] R := CTm.newlock P

def acquire (x : Var Γ (.base T.lck)) : (backend T).Op Γ [] R := CTm.acquire (.var x)

def release (x : Var Γ (.base T.lck)) : (backend T).Op Γ [] R := CTm.release (.var x)

def destroy (x : Var Γ (.base T.lck)) : (backend T).Op Γ [] R := CTm.destroy (.var x)

def done : CTm T Γ (.arr .unit) .reg := .app .stoup .unit

end Silmaril.SSA.BlockSyntax.Concurrent
