module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ReflectedReplay

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Skeleton.PostPopVC.TypedOr
open Reflected Installed
open GuardBinding.Semantics (Valuation)
open Replay (Model meaning)

theorem model_agreement {p : LinkedPacket} {ref : Nat} (q : Linked p ref) (v : Valuation) (m : Model) :
    Replay.Holds p.nodes (realizeBool v m) ref ↔ q.quote.value v := by
  simp [Replay.Holds,q.exactRef,q.quote.agree v m]

theorem tracker_agreement {p : LinkedPacket} (t : NamedTracker p) (v : Valuation) (m : Model) :
    Replay.Holds p.nodes (realizeBool v m) p.tracker ↔ v.bool (smtName t.name) = true := by
  rw [Replay.Holds]
  simp only [t.exactRef, Option.some.injEq, exists_eq_left']
  change (realizeBool v m).atom (scalar boolSort t.name) ↔ _
  simp [realizeBool,scalarName,scalar,t.validName]

theorem reflected_sound {dag asserted table : ByteArray} {r : Replay.Scoped.Result} (v : Valuation) (m : Model)
    (h : Replay.Scoped.validate dag asserted table = some r) (input : ReflectedInputs r v) :
    Replay.Holds r.terms (realizeBool v m) r.ref := by
  apply Replay.Scoped.validate_sound_on h
  intro s hs k t href ht
  obtain ⟨q,hq⟩ := input s hs
  have same : k = q.ref := Option.some.inj (href.symm.trans q.exactSource)
  subst k
  obtain ⟨u,hu,truth⟩ := (model_agreement q.linked v m).mpr hq
  rw [ht] at hu
  cases hu
  exact truth

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.ReflectedReplay
