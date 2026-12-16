module

public import Silmaril.SSA.Conservativity.Defs

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

theorem structural_reflects {u v : LTm S Γ l p} {L : LTyR T.parts Γ l} {M : Refinement T Γ p}
    (h : CDerOn Sg 𝓔 Ax Structural ((equation L u v M).judg b)) : LEqv u v := by
  cases p with
  | reg => exact ConcurrentSyntax.reflect_region h
  | lab _ => exact ConcurrentSyntax.reflect_label h

end SSA.Conservativity.Proofs
