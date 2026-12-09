module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Parent1281

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay
open Replay.Scoped (notTerm)
open Replay.Scoped.Parent1281

theorem typed_sound {dag asserted table : ByteArray} {r : Replay.Scoped.Result}
    (h : Replay.Scoped.validate dag asserted table = some r) (q : Linked r) (m : Replay.Model)
    (b : pnviDenote m q.pointer = pnviDenote m q.allocated)
    (a : pnviDenote m q.aliased = pnviDenote m q.pointer) :
    pnviDenote m q.aliased ≠ .null := by
  have inputs : InputsOn r.packet m r.sources := by
    intro s hs k t hk ht
    have member : s = .slot 172 ∨ s = .slot 173 := by
      rcases q.support with h | h
      · simpa [h] using hs
      · simpa [h,or_comm] using hs
    rcases member with rfl | rfl
    · rw [q.slot172] at hk
      cases hk
      rw [q.binding] at ht
      cases ht
      exact b
    · rw [q.slot173] at hk
      cases hk
      rw [q.aliasBinding] at ht
      cases ht
      exact a
  obtain ⟨t,ht,hv⟩ := Replay.Scoped.validate_sound_on h inputs
  rw [q.conclusion] at ht
  cases ht
  exact fun hn => hv hn.symm

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Parent1281
