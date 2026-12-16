module

public import Silmaril.SSA.MixedSafety.Visibility.Defs

@[expose] public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.Nom SSA.SepAlg
open scoped ProdAlg

variable {𝔸 W Y : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Y]
  {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]

/-- A functional read has at most one reply. Failure here denotes a fault. -/
noncomputable def read (P : Fam 𝔸 Y W) (w : W) : Option Y :=
  open Classical in
  if h : P.Functional ∧ ∃ y, Reads P w y then some h.2.choose else none

/-- The typed thread machine permits only functional observations among
ghost actions. This normal form records the reply, with no machine state. -/
noncomputable def reply : (g : GKind I) → GKind.Arg 𝔸 El W g → W → Option (GKind.Ret 𝔸 El g)
  | .observe _, P, w => read P w
  | .inhale _, _, _ | .exhale _, _, _ | .new, _, _ => none

end Silmaril.SSA.MixedSafety
