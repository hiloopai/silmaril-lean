module

public import Silmaril.Proofs.SSA.RecordDerivations.Normalize
public import Silmaril.Proofs.SSA.RecordDerivations.Merge

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

theorem join (d : Outer Direct (.eqLab L t u M)) (e : Outer Direct (.eqLab K t u V)) :
    Holds (L.meet K) t u (M.meet V) :=
  Form.join (normalize d) (normalize e)

theorem meet (d : Outer Direct (.eqLab L t u M)) (e : Outer Direct (.eqLab L t u V)) :
    Holds L t u (M.meet V) :=
  wider (fun γ x => by rw [LTyR.at_meet, Set.union_self]) (join d e)

end SSA.RecordDerivations.Proofs
