module

import Silmaril.Semantics.FunctionBag.LinkCollection.Thms
import Silmaril.Semantics.Linking.Relational.Thms

/-! A checked cross-owner link, collection comparisons and the exact inventory order. -/

namespace Silmaril.Semantics.FunctionBag.LinkCollection.Examples

open Linking.Relational

private abbrev Program := PackedBag Unit Unit Nat String

private def callerId : FunctionId := ⟨0, 0⟩
private def calleeId : FunctionId := ⟨1, 0⟩
private def required : Import Unit Unit :=
  ⟨⟨"call", (callerId, 0), some calleeId⟩, "callee", (), []⟩
private def offered : Export Unit Unit :=
  ⟨⟨"entry", calleeId, some (callerId, 0)⟩, "callee", (), []⟩
private def binding : Binding Unit Unit := ⟨required, offered⟩

private def caller : Program :=
  ⟨⟨[callerId], [], [required], [], []⟩, ⟨fun _ => 10, ["caller gap"]⟩⟩
private def callee : Program :=
  ⟨⟨[calleeId], [], [], [offered], []⟩, ⟨fun _ => 20, ["callee gap"]⟩⟩

private def policy : LinkPolicy Unit Unit Nat where
  permits b := b.wire.caller.owner = 0
  placed base bindings := base = 16 ∧ bindings.length ≤ 1

private def witness : LinkWitness (caller.1.append callee.1) policy where
  bindings := [binding]
  placement := 16
  checked := by decide
  permits := by
    intro b hb
    rw [List.mem_singleton.mp hb]
    change binding.wire.caller.owner = 0
    decide
  placed := by
    change 16 = 16 ∧ [binding].length ≤ 1
    decide

private def closed : Program := ⟨witness.flatten, witness.flattenBag (appendBags caller.2 callee.2)⟩

private theorem closed_link : ((caller, callee), closed) ∈ binaryLink policy :=
  binaryLink_iff.mpr ⟨by decide, witness, rfl⟩

private theorem closes_cross_owner_call :
    ([caller, callee], closed) ∈ listLink (binaryLink policy) ∧
    closed.1.wires = [binding.wire] ∧ closed.1.imports = [] ∧ closed.1.exports = [] ∧
    closed.2.body ⟨callerId, by decide⟩ = 10 ∧ closed.2.body ⟨calleeId, by decide⟩ = 20 ∧
    closed.2.residual = ["caller gap", "callee gap"] :=
  ⟨(listFold_pair _ _ _).mpr closed_link, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The exact shape records the order of the combined inventory. -/
private theorem reverse_cannot_link : ((callee, caller), closed) ∉ binaryLink policy := by
  intro h
  obtain ⟨_, w, eq⟩ := binaryLink_iff.mp h
  have members := congrArg (fun p : Program => p.1.members) eq
  change [callerId, calleeId] = [calleeId, callerId] at members
  exact (by decide : [callerId, calleeId] ≠ [calleeId, callerId]) members

private theorem multiset_accepts_another_order :
    (([callee, caller] : List Program), closed) ∉ listLink (binaryLink policy) ∧
    ((↑([callee, caller] : List Program) : Multiset Program), closed) ∈ multisetLink (binaryLink policy) := by
  refine ⟨fun h => reverse_cannot_link ((listFold_pair _ _ _).mp h), ?_⟩
  exact ⟨[caller, callee], Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ []), closes_cross_owner_call.1⟩

/-- The unrestricted relation top includes an invalid sibling combination. -/
private theorem duplicate_owner_slot : ((caller, caller), caller) ∉ binaryLink policy :=
  fun h => (by decide : ¬ (caller.1.append caller.1).Valid) (binaryLink_iff.mp h).1

end Silmaril.Semantics.FunctionBag.LinkCollection.Examples
