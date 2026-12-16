module

public import Silmaril.Proofs.SSA.WitnessCuts.Normalize
public import Silmaril.Proofs.SSA.WitnessCuts.Scope
public import Silmaril.Proofs.SSA.WitnessCuts.Exits

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u v : RTm (model N) Γ l (.lab k)} {p q : Spine}

theorem realize (d : Core p t u M) (a : Omits t) (b : Omits u) (f : p.clients t) (g : p.clients u) :
    Scoped (.eqLab (anyExit N Γ l) t u M) := by
  induction d with
  | id h => exact build (.effEqLab (build (.reflLab (.lab h))) rfl (LTyR.set_set ..))
  | record h => exact .record h
  | fst _ i ih => exact limit (build (.congFst (ih (of_fst a) (of_fst b) f g))) i
  | snd _ i ih => exact limit (build (.congSnd (ih (of_snd a) (of_snd b) f g))) i
  | pair _ _ i ih ik =>
    have c := ih (of_pair a).1 (of_pair b).1 f.1 g.1
    have e := ik (of_pair a).2 (of_pair b).2 f.2 g.2
    exact limit (build (.congPair c e)) i
  | slet _ _ m i ih ik =>
    have c := ih (of_slet a).1 (of_slet b).1 f.1 g.1
    have e := ik (of_slet a).2 (of_slet b).2 f.2.1 g.2.1
    have e' := restore (m.first.typing f.2.2) (m.last.typing g.2.2) (of_slet a).2 (of_slet b).2 e
    exact limit (build (.congSletLab c e')) i
  | fix _ _ m i ih ik =>
    have c := ih (of_fix a).1 (of_fix b).1 f.1 g.1
    have e := ik (of_fix a).2 (of_fix b).2 f.2.1 g.2.1
    have e' := restore (m.first.typing f.2.2) (m.last.typing g.2.2) (of_fix a).2 (of_fix b).2 e
    exact limit (build (.congFix c e')) i

theorem localize (d : Path p L t u M) (a : Omits t) (b : Omits u) (f : p.clients t) (g : p.clients u) :
    Scoped (.eqLab L t u M) := by
  have e := realize ((normalize d).restrict (into M)) a b f g
  obtain ⟨ct, cu⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ b => b) (erase d)
  exact restore ct cu a b e

end SSA.WitnessCuts.Proofs
