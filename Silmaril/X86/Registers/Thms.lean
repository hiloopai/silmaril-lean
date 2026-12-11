module

public import Silmaril.X86.Registers.Defs
public import Silmaril.Machine.ArchFragment.Codec.Thms

public section
namespace Silmaril.X86.Registers

namespace RegisterSet

theorem subset_union_left (S T : RegisterSet) : S.subset (union S T) :=
  fun _ h => Bool.or_eq_true_iff.mpr (.inl h)

theorem subset_union_right (S T : RegisterSet) : T.subset (union S T) :=
  fun _ h => Bool.or_eq_true_iff.mpr (.inr h)

theorem names_subset {ks : List Register} {S : RegisterSet} (h : ks.all S) :
    (names ks).subset S := fun r hr => List.all_eq_true.mp h r (of_decide_eq_true hr)

theorem core_subset_features : core.subset features := by
  intro r h
  cases r <;> simp_all [features, core]

end RegisterSet

theorem selected_extra {F Extra : Type} {S T : RegisterSet} [Implements F T]
    (h : S.subset T) (f : WithExtra F Extra) : selected h f = selected h f.regs := rfl

open Machine.ArchFragment.Registers (restrict)

variable {S T : RegisterSet} (x : Registers S) (y : Registers T)

theorem merge_left : restrict (S.subset_union_left T) (merge x y) = x := by
  funext ⟨r, h⟩
  simp [restrict, merge, h]

theorem merge_right (agree : ∀ r hs ht, x ⟨r, hs⟩ = y ⟨r, ht⟩) :
    restrict (S.subset_union_right T) (merge x y) = y := by
  funext ⟨r, h⟩
  by_cases hs : S r = true <;> simp [restrict, merge, hs]
  exact agree r hs h

end Silmaril.X86.Registers
