module

public import Silmaril.SSA.MixedSafety.Stage.Defs
public import Silmaril.SSA.MixedSafety.Typed.Defs

@[expose] public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Ref
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : ModelD16 𝔸 S (State 𝔸 F)} (T : ThrModelD16 I)
  (f : ActSig.Hom 𝔸 (actSigOf S I.base) (Atomic.asig 𝔸))
  (sem : RSem 𝔸 (Atomic.CMem 𝔸 F) T.Fml) (app : F → Val 𝔸 → T.Fml)

/-- Interpret typed actions by a signature map. Ghost arguments pass
unchanged. The known part is current on its RA histories. Its logical
erasure exposes cells to assertions, while the machine reads the heap. -/
noncomputable def aPart : SafeRel T :=
  partRel T ((parts 𝔸 F I.ty).restrict (ghostMap I.ty (State 𝔸 F) f).withView) sem
    (pullFamily (ghostMap I.ty (State 𝔸 F) f) (atFamG I.ty sem app))
    logical (fun V p => Cur V p.1)

end Silmaril.SSA.MixedSafety
