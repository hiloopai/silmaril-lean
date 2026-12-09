module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ReflectedReplay

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected

open GuardBinding.Semantics (Valuation)
open Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC

/-- The proof-carrying reflection agrees at the exact packet reference under
one valuation and its shared replay realization. -/
theorem model_agreement {p : LinkedPacket} {ref : Nat} (q : Linked p ref) (v : Valuation) (m : Replay.Model) :
    Replay.Holds p.nodes (realizeBool v m) ref ↔ q.quote.value v :=
  ReflectedReplay.model_agreement q v m

/-- The effective tracker is the value of the exact packet constant, not a
Boolean default and not the separate tracking implication. -/
theorem tracker_agreement {p : LinkedPacket} (t : NamedTracker p) (v : Valuation) (m : Replay.Model) :
    Replay.Holds p.nodes (realizeBool v m) p.tracker ↔ v.bool (Installed.smtName t.name) = true :=
  ReflectedReplay.tracker_agreement t v m

/-- Every asserted dependency of the selected closed row must be reflected
and true. Unrelated installed inputs are not premises of this theorem. -/
theorem reflected_sound {dag asserted table : ByteArray} {r : Replay.Scoped.Result} (v : Valuation) (m : Replay.Model)
    (h : Replay.Scoped.validate dag asserted table = some r) (inputs : ReflectedInputs r v) :
    Replay.Holds r.terms (realizeBool v m) r.ref :=
  ReflectedReplay.reflected_sound v m h inputs

/-- Offered facts suffice only if they include every computed source. -/
theorem offered_sound {dag asserted table : ByteArray} {r : Replay.Scoped.Result} {offered : List Asserted.Source}
    (v : Valuation) (m : Replay.Model) (h : Replay.Scoped.validate dag asserted table = some r)
    (covered : covers r offered = true) (facts : ∀ s ∈ offered, ∃ q : SourceQuote r.packet s, q.linked.quote.value v) :
    Replay.Holds r.terms (realizeBool v m) r.ref :=
  reflected_sound v m h (fun s hs => facts s (List.contains_iff_mem.mp (List.all_eq_true.mp covered s hs)))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected
