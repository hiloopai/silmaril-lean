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

end Silmaril.X86.Registers
