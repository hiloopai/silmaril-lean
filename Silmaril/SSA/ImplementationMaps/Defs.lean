module

public import Silmaril.SSA.ImplementationMaps.Rules.Thms

/-! # Implementing actions of Neel Krishnaswami's refined calculus -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- A value-computing implementation. The action can disappear entirely from the tree. -/
def returning {f : S.EOp} (p : Tm S .pure [S.esrc f] (S.etrg f)) : Body I f :=
  .app .stoup p

def Effects.identity (b : (f : S.EOp) → Option (Body I f)) (E : EffAlg I) :
    Effects (Syntax.actions b) E E where
  send := id
  one := rfl
  seq _ _ := rfl
  join _ _ := rfl
  star _ := rfl
  wk _ := rfl
  inhale := rfl
  exhale := rfl
  observe := rfl
  new := rfl
  par := rfl
  le h := h
  pred _ _ := Iff.rfl

end SSA.Ref.ImplementationMaps
