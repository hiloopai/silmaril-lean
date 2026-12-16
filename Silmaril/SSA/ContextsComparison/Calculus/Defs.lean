module

public import Silmaril.SSA.Krishnaswami.Conc.EqLaw.Thms

/-! # Havoc at an arrow label in Neel Krishnaswami's concurrent §4.9

See `NOTICES/KrishnaswamiSSA`. The footprint may depend on the
label argument. The two moves are the pinned heap ghost operations. -/

@[expose] public section

namespace SSA.ContextsComparison.Calculus

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}

/-- Havoc the indicated part before each call to the original label. -/
noncomputable def hv (Q : Assn I (A :: Γ)) (t : CTm T Γ l (.lab (.arr A))) :
    CTm T Γ l (.lab (.arr A)) :=
  .lam (CTm.havoc Q (.app t.wk (.var .z)))

end SSA.ContextsComparison.Calculus
