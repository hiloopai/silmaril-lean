module

import Silmaril.Semantics.FunctionBag.Algebra.Thms

/-! An owner with two definitions, a second owner, and an open boundary. -/

namespace Silmaril.Semantics.FunctionBag.AtomicExample

private def front : FunctionId := ⟨0, 0⟩
private def helper : FunctionId := ⟨0, 1⟩
private def other : FunctionId := ⟨1, 0⟩
private def missing : FunctionId := ⟨2, 0⟩

private def helperCall : Wire := ⟨front, 0, helper⟩
private def crossCall : Wire := ⟨front, 1, other⟩
private def loop : Wire := ⟨helper, 2, helper⟩

private def unknown : Import Unit Bool := ⟨⟨"host", (helper, 3), none⟩, "host", (), [true]⟩
private def dangling : Import Unit Bool :=
  ⟨⟨"missing", (front, 4), some missing⟩, "missing", (), [false]⟩
private def helperAlias : Export Unit Bool := ⟨⟨"helper", helper, none⟩, "helper", (), [true]⟩
private def ingress : Export Unit Bool :=
  ⟨⟨"other/site", other, some (front, 1)⟩, "other", (), []⟩
private def api : Export Unit Bool := ⟨⟨"front", front, none⟩, "front", (), [false, true]⟩

private def cut : Shape Unit Bool :=
  ⟨[front, helper, other], [helperCall, crossCall, loop], [unknown, dangling],
    [helperAlias, ingress, api], [false, true]⟩

private theorem valid : cut.Valid := by decide

private def source : Bag cut FunctionId Nat := ⟨Subtype.val, [7]⟩
private def target : Bag cut Nat Nat := ⟨fun f => f.val.slot, [7]⟩

private def frontMember : {f // f ∈ cut.members} := ⟨front, by decide⟩
private def helperMember : {f // f ∈ cut.members} := ⟨helper, by decide⟩
private def keep (o : Export Unit Bool) : Bool := o.cut.name == "front"

theorem owner_and_singleton : (cut.ownerSlice 0).members = [front, helper] ∧
    (cut.ownerSlice 0).wires = [helperCall, loop] ∧
    (cut.singleton front).wires = [] ∧
    cut.outgoingWires [front] = [helperCall, crossCall] ∧
    (cut.singleton helper).wires = [loop] ∧
    (cut.singleton helper).imports = [unknown] ∧
    (cut.singleton other).exports = [ingress] ∧
    (source.singleton helperMember).singletonBody = helper := by decide

theorem unresolved : (cut.singleton front).imports = [dangling] ∧
    cut.danglingImports = [dangling] ∧ (cut.singleton helper).danglingImports = [] := by decide

theorem assembled :
    cut.wiring.recompose (fun f => cut.singleton f.val) = cut :=
  Shape.recompose_singletons valid

example :
    cast (congrArg (fun s => Bag s FunctionId Nat) assembled)
      (Bag.recompose cut.wiring (fun f => cut.singleton f.val) source.singleton
        (fun f => List.mem_singleton_self f.val) source.residual) = source :=
  source.recompose_singletons valid

theorem hidden_helper :
    (cut.restrictAPI keep).exports = [ingress, api] ∧ cut.hiddenExports keep = [helperAlias] ∧
    (cut.restrictAPI keep).imports = [unknown, dangling] ∧
    (source.restrictAPI keep).body helperMember = helper ∧
    (cut.restrictAPI keep).Allows front (.internal 0 helper) := by decide

private def rows (_ : FunctionId) : SetRel FunctionId Nat := FunctionId.slot.graph

theorem row_translation : (source, target) ∈ Bag.Rel.pointwise cut rows SetRel.id :=
  ⟨fun _ => rfl, rfl⟩

theorem singleton_translation :
    (source.singleton helperMember, target.singleton helperMember) ∈
      Bag.Rel.pointwise (cut.singleton helper) rows SetRel.id :=
  (Bag.Rel.pointwise_singleton_iff helper rows SetRel.id _ _).mpr ⟨row_translation.1 helperMember, rfl⟩

theorem restricted_translation :
    (source.restrictAPI keep, target.restrictAPI keep) ∈
      Bag.Rel.pointwise (cut.restrictAPI keep) rows SetRel.id :=
  (Bag.Rel.pointwise_restrictAPI rows SetRel.id source target keep).mpr row_translation

private def step (body : FunctionId) (_ : Unit) (trace : List Bool)
    (move : Transfer) (_ : Unit) : Prop :=
  (body = front ∧ trace = [false] ∧ move = .internal 0 helper) ∨
  (body = helper ∧ trace = [true] ∧ move = .openPort "host")

/-- The restricted program still calls the hidden helper and reaches the open
host port. The trace uses the original steps and dispatch decisions. -/
theorem run_after_hiding :
    Run (Step.Within (cut.restrictAPI keep) ((source.restrictAPI keep).step step))
      front () [false, true] (some "host") () := by
  refine .internal (site := 0) (target := helper) (middle := ())
    (first := [false]) (rest := [true]) ?_ (.openPort ?_)
  · exact ⟨⟨frontMember.property, Or.inl ⟨rfl, rfl, rfl⟩⟩, by decide⟩
  · exact ⟨⟨helperMember.property, Or.inr ⟨rfl, rfl, rfl⟩⟩, ⟨unknown, by decide, rfl, rfl⟩⟩

end Silmaril.Semantics.FunctionBag.AtomicExample
