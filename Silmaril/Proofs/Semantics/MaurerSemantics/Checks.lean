module

import Silmaril.Semantics.MaurerSemantics.Machines.Thms

/-! End-to-end regression. Clearing a set bit succeeds and returns false.
Clearing it again is undefined. Two action names share the same operation. -/

namespace Silmaril.Semantics.MaurerSemantics.Checks

open MaurerWP Silmaril.Relational.UB

private abbrev memory := (Set.univ : Set (Unit → Bool))
private def bit (b : Bool) : ↥memory := ⟨fun _ => b, Set.mem_univ _⟩

private abbrev clear : MaurerUB.Computer where
  M := Unit
  B := Bool
  S := memory
  Op := Unit
  step _ s := if s.val () then some (bit false) else none
  base_nontrivial := inferInstance
  splice _ _ _ _ := Set.mem_univ _
  finiteDiff _ _ := Set.toFinite _

private abbrev device : MaurerUB.Machine where
  computer := clear
  memory_nonempty := ⟨()⟩
  A := Bool
  interp _ := ((), ())
  encode := id
  encode_injective := Function.injective_id
  reply_valid _ s := ⟨s.val (), rfl⟩

private def m := withRepliesDecide device
private def start : device.State × List Bool := (bit true, [])
private def stop : device.State × List Bool := (bit false, [false])

example : (program clear.step).May ([()], bit true) (.returned (bit false)) :=
  (returns_iff ..).mpr rfl

example : Operational.explore (next m) 1 ([true, false], start) =
    [([true], ([false], stop))] := rfl

example : Operational.explore (next m) 2 ([true, false], start) = [] := rfl

example : (program m).May ([true], start) (.returned stop) := (returns_iff ..).mpr rfl

example : SOS.Derives (rules m) (([true], start), some stop) := (derives_iff ..).mpr rfl

example : denote m [true] start = Catastrophic.pure stop :=
  (denote_return ..).mpr ((returns_iff ..).mpr rfl)

example : (program m).UBReachable ([true, false], start) := (ub_iff ..).mpr rfl

example : SOS.Derives (rules m) (([true, false], start), none) := (derives_iff ..).mpr rfl

example : denote m [true, false] start = ⊤ := (denote_ub ..).mpr ((ub_iff ..).mpr rfl)

example : device.replies [true] (bit true) = some [false] := by
  have h : (program m).May ([true], start) (.returned stop) := (returns_iff ..).mpr rfl
  rw [m, withRepliesDecide_eq] at h
  exact ((replies_return device _ _ _ _).mp h).2

example (C : MaurerMachine.Computer) (w : List C.Op) (s : C.State) :
    SOS.Derives (rules (total C.step)) ((w, s), some (C.run w s)) := by simp

example (T : MaurerMachine.Machine) (w : List T.A) (s : T.State) :
    (program (totalReplies T)).May (w, (s, [])) (.returned (T.run w s, T.replies w s)) := by
  simp

end Silmaril.Semantics.MaurerSemantics.Checks
