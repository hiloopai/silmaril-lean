module

public import Silmaril.SSA.ExecGhost.Regions.Thms

/-!
# Scope, validity and silent loops in Neel Krishnaswami's threaded λ_lab

Three new test regions for S12. The loop jumps to its own label after
a valid observation. The other two terms violate different premises.
-/

@[expose] public section

namespace SSA.ExecGhost

open Nom Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (T : ThrModel I)

/-- Observe unit at emp, then jump back to the same label. -/
def observeLoop : CTm T [] (.arr .unit) .reg :=
  .app (.fix .stoup (.lam (.observe .unit .emp (.app (.snd .stoup) .unit)))) .unit

/-- No observation witness exists. Returning unit uses no ghost input. -/
def observeFalse : CTm T [] (.arr .unit) .reg :=
  .observe .unit .bot (.app .stoup .unit)

/-- This jump uses the value bound by observe. It is rejected by the scope check. -/
def leak (A : S.Ty) (P : Assn I [A]) : CTm T [] (.arr A) .reg :=
  .observe A P (.app .stoup (.var .z))

end SSA.ExecGhost
