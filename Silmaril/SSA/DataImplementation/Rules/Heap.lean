module

public import Silmaril.SSA.DataImplementation.Syntax.Thms

/-! # Reserve the public heap operations before installing implementations -/

@[expose] public section

namespace SSA.Ref.DataImplementation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {J : Model 𝔸 T W}

/-- Identify the same heap primitive in two signatures. The input
and reply protocols must coincide after the type substitution. -/
structure Retained (F : Image S T) (f : S.EOp) where
  target : T.EOp
  src : T.esrc target = F.ty (S.esrc f)
  trg : T.etrg target = F.ty (S.etrg f)

def Retained.call {f : S.EOp} (h : Retained F f) : Call J (F.ty (S.esrc f)) (F.ty (S.etrg f)) :=
  h.src ▸ h.trg ▸ Call.keep h.target

/-- The heap table wins even when the user code table supplies other bodies. -/
def withHeap (heap : ∀ f, Option (Retained F f)) (code : Calls F J) : Calls F J := fun f =>
  match heap f with
  | some h => h.call
  | none => code f

theorem withHeap_keeps (heap : ∀ f, Option (Retained F f)) (code : Calls F J)
    {f : S.EOp} {h : Retained F f} (hh : heap f = some h) :
    withHeap heap code f = h.call := by simp only [withHeap, hh]

end SSA.Ref.DataImplementation
