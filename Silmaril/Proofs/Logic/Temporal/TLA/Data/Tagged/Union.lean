module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Thms

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.UnionProofs

universe u

public theorem mem_sUnion {s : SetData.{u}} {x : Value.{u}} :
    s.sUnion.mem x ↔ ∃ t : SetData.{u}, s.mem (.set t) ∧ t.mem x := by
  change x.code ∈ (ZFSet.range fun member : s.codes =>
    ((Value.mk member.val).asSet.getD SetData.empty).codes).sUnion ↔ _
  simp only [ZFSet.mem_sUnion, ZFSet.mem_range]
  constructor
  · rintro ⟨_, ⟨⟨code, hcode⟩, rfl⟩, hx⟩
    change x.code ∈ ((Value.mk code).asSet.getD SetData.empty).codes at hx
    cases h : (Value.mk code).asSet with
    | none =>
      rw [h] at hx
      exact False.elim (ZFSet.notMem_empty x.code hx)
    | some t =>
      have eq := Value.asSet_eq_some.mp h
      exact ⟨t, by simpa [SetData.mem, congrArg Value.code eq] using hcode,
        by simpa [h, SetData.mem] using hx⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨t.codes, ⟨⟨(Value.set t).code, ht⟩, ?_⟩, hx⟩
    change ((Value.set t).asSet.getD SetData.empty).codes = t.codes
    simp

end Silmaril.Logic.Temporal.TLA.Data.Tagged.UnionProofs
