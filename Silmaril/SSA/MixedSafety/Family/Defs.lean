module

public import Silmaril.SSA.MixedSafety.Relabel.Defs
public import Silmaril.SSA.Krishnaswami.Ghost.Step.Defs

@[expose] public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.RAV SSA.Nom SSA.SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M F I : Type} [NomSepAlg 𝔸 M] [Nominal 𝔸 F]
  (El : I → Type) [∀ i, Nominal 𝔸 (El i)] (W : Type) [NomSepAlg 𝔸 W]

/-- Keep every field of an extra clause at the corresponding machine kind. -/
def liftClause {k : S.Kind} (C : XCl 𝔸 S M F k) :
    XCl 𝔸 (ghostSig 𝔸 S El W) M F (.inl k) :=
  ⟨C.holds, C.mono, C.grow, C.weaken, C.frame, C.above⟩

/-- Ghost kinds use the framed machine step. They cannot bypass a fault
by invoking an extra logical clause. -/
def ghostFamily (E : XFam 𝔸 S M F) : XFam 𝔸 (ghostSig 𝔸 S El W) M F
  | .inl k => (E k).map (liftClause El W)
  | .inr _ => none

end Silmaril.SSA.MixedSafety
