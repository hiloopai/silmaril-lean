module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Defs
import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt

open Cat

variable {n : Nat} {x : Fixed n} {w : Choices n}

theorem latestSourceProof (valid : (x.witness w).check x.active x.initial = true)
    (order : ∀ {a b}, x.active a = true → x.active b = true → a < b → (RC11.matrix (x.env w) "sb").Holds a b)
    (noRmw : ∀ a, x.active a = true → x.kind a ≠ .rmw)
    (oneSlot : ∀ a b, x.active a = true → x.active b = true → (x.kind a).isWrite = true →
      (x.kind b).isWrite = true → x.sameLoc a b = true)
    {bits : List Bool} (run : RC11.program.evalChecks (x.env w) = .ok bits) (accepted : bits.all id = true)
    {r : Fin n} (ar : x.active r = true) (rr : (x.kind r).isRead = true) :
    RC11.LatestWrite (x.env w) r (w.rf r) ∧ x.value.Allows r (w.rf r) := by
  have base := (BaseWitness.check_iff (x.witness w) x.active x.initial).mp valid
  have src := base.1 r ⟨rr, ar⟩
  have rf : (x.env w).rel .rf (w.rf r) r = true :=
    (BaseWitness.rf_iff (x.witness w) (w.rf r) r).mpr ⟨rr,rfl⟩
  have sources : RC11.ReadSources (x.env w) r := ⟨ar, rr, ⟨w.rf r, rf⟩, by
    intro j edge
    have eq := ((BaseWitness.rf_iff (x.witness w) j r).mp edge).2
    subst j
    exact ⟨src.2.2.2,src.1⟩⟩
  have slot : RC11.OrderedSlot (x.env w) := by
    refine ⟨order,?_,?_⟩
    · intro a aa ra
      change (x.kind a).isRead = true at ra
      change (x.kind a).isWrite = false
      have no := noRmw a aa
      cases h : x.kind a <;> simp_all [BaseWitness.Kind.isRead, BaseWitness.Kind.isWrite]
    · intro a b aa ab wa wb ne
      have loc := oneSlot a b aa ab wa wb
      have unequal := base.2.1 a b ⟨wa, wb, aa, ab, ne, loc⟩
      change w.clock a ≠ w.clock b at unequal
      rcases (show w.clock a < w.clock b ∨ w.clock b < w.clock a by omega) with abClock | baClock
      · exact .inl ((BaseWitness.co_iff (x.witness w) a b).mpr ⟨abClock,wa,wb,loc⟩)
      · exact .inr ((BaseWitness.co_iff (x.witness w) b a).mpr ⟨baClock,wb,wa,oneSlot b a ab aa wb wa⟩)
  exact ⟨(RC11.rf_iff_latest slot sources run accepted).mp rf,src.2.2.1⟩

end Silmaril.Cerberus.Bmc.WitnessSmt
