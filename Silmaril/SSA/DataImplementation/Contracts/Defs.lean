module

public import Silmaril.SSA.DataImplementation.Model.Thms
public import Silmaril.SSA.DataImplementation.Rules.Thms
public import Silmaril.SSA.ImplementationMaps.Validity.Defs

/-! # The open instance of an action contract in theory §7.2 -/

@[expose] public section

namespace SSA.Ref.DataImplementation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}

def Call.IsCode : {A B : T.Ty} → Call J A B → Prop
  | _, _, .keep _ => False
  | _, _, .code _ => True

/-- Only the generic argument and ghost instance is needed for (I2).
This needs neither source grades nor validity of the source axioms. -/
def Values.OpenContract (V : Values F I J) (C : Calls F J) (Z : Specs J) (D : EffAlg J)
    (U : Specs I) (f : S.EOp) : Prop :=
  let v := ImplementationMaps.input U f
  ∃ a, (C f).Correct Z D (U.fresh f) (F.value v) (V.assn ((U.sp f).preAt v (.var .z)))
    (V.assn ((U.sp f).postAt v (.var .z))) a ∧ ((C f).IsCode → D.pred .nb a)

theorem Rules.openContract {V : Values F I J} {E : EffAlg I} {D : EffAlg J}
    {G : Effects V E D} {C : Calls F J} {U : Specs I} {Z : Specs J} (h : Rules G C U Z)
    (f : S.EOp) (nb : (C f).IsCode → E.pred .nb (E.act f (ImplementationMaps.input U f))) :
    V.OpenContract C Z D U f :=
  ⟨_, h.act _ _, fun k => (G.pred .nb _).mpr (nb k)⟩

end SSA.Ref.DataImplementation
