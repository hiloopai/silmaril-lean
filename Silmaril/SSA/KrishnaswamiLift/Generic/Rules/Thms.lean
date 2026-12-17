module

public import Silmaril.SSA.KrishnaswamiLift.Generic.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms

/-!
Silmaril compatibility lemmas for Neel Krishnaswami's *ssa-v2*.
Dropping the partial-mode restriction on the read-only rule preserves
all derivations, including equations with either thread flag.
-/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}
  {𝒪 : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T}

theorem CDer.toPrevious {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j) :
    Vff77e904.Ref.CDer 𝒪 𝓔 Ax j :=
  h.toOn.toPrevious.toCDer

theorem CEq.toPrevious {b : Bool} {j : CEqJ T} (h : CEq 𝒪 𝓔 Ax b j) :
    Vff77e904.Ref.CEq 𝒪 𝓔 Ax b j :=
  CDer.toPrevious h

end SSA.V2cf150ea.Ref
