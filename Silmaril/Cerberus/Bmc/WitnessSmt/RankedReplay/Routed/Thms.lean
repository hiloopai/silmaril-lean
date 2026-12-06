module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Routed.Defs
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.RoutedReplay
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Core Core.Dynamics Core.MemoryTrace.IntSlot

variable {n : Nat} {c : Carrier n} {x : Fixed (n+1)} {w : Choices (n+1)}
  {file : Program} {labels : Labels} {id addr : Int} {s t : State}

theorem Linked.routedAgreement (l : Linked c x) (pass : Passes x w)
    (p : RoutedSegmentPlan c file labels id addr s c.initial (Carrier.rows x) t) :
    RoutedAgreement l file labels id addr s t := routedAgreementProof l pass p

theorem Linked.routedAgreement_of_script (l : Linked c x) {ρ : Silmaril.Logic.Smt.Model}
    (ok : (script x).Holds ρ) (p : RoutedSegmentPlan c file labels id addr s c.initial (Carrier.rows x) t) :
    RoutedAgreement l file labels id addr s t :=
  (decode_of_holds ok).elim (fun _ ⟨_,pass⟩ => l.routedAgreement pass p)

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay
