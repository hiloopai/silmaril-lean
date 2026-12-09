module

public import Silmaril.Semantics.MaurerMachine.Thms
import Silmaril.Proofs.Semantics.MaurerMachine.Composition

/-! Sequential composition, independence and reply dependencies. -/

public section

namespace Silmaril.Semantics.MaurerMachine
namespace Computer

variable (C : Computer) (f g : C.State → C.State)

theorem outputRegion_comp :
    C.outputRegion (g ∘ f) ⊆ C.outputRegion f ∪ C.outputRegion g :=
  Proofs.Semantics.MaurerMachine.outputRegion_comp C f g

/-- A change that the second operation cannot overwrite survives composition. -/
theorem outputRegion_diff_subset_comp :
    C.outputRegion f \ C.outputRegion g ⊆ C.outputRegion (g ∘ f) := by
  rintro m ⟨⟨s, hn⟩, hg⟩
  exact ⟨s, fun he => hn ((C.frame g (f s) hg).symm.trans he)⟩

theorem agree_after (I : Set C.M) (s t : C.State)
    (h : C.Agree (C.inputRegion f ∪ (I \ C.outputRegion f)) s t) :
    C.Agree I (f s) (f t) :=
  Proofs.Semantics.MaurerMachine.agree_after C f I s t h

/-- An upper bound for the support of any post-state observation. -/
theorem support_comp {Y : Type*} (k : C.State → Y) :
    C.support (k ∘ f) ⊆ C.inputRegion f ∪ (C.support k \ C.outputRegion f) :=
  (C.support_subset_iff _ _).2 fun s t h =>
    C.support_determines k _ _ (C.agree_after f _ s t h)

theorem inputRegion_comp :
    C.inputRegion (g ∘ f) ⊆ C.inputRegion f ∪ (C.inputRegion g \ C.outputRegion f) :=
  Proofs.Semantics.MaurerMachine.inputRegion_comp C f g

/-- Disjoint writes and absence of read/write conflicts allow reordering.
The conclusion compares state transformations only. -/
theorem commute (ww : Disjoint (C.outputRegion f) (C.outputRegion g))
    (wr : Disjoint (C.outputRegion f) (C.inputRegion g))
    (rw : Disjoint (C.inputRegion f) (C.outputRegion g)) :
    g ∘ f = f ∘ g :=
  Proofs.Semantics.MaurerMachine.commute C f g ww wr rw

end Computer

/-- If the operation never changes the reply cell, its old value can matter
even though reading it need have no effect on the output region. -/
theorem Machine.reply_support (H : Machine) (a : H.A) :
    H.computer.support (H.reply a) ⊆ H.computer.inputRegion (H.step a) ∪
      ({H.cell a} \ H.computer.outputRegion (H.step a)) :=
  Proofs.Semantics.MaurerMachine.reply_support H a

end Silmaril.Semantics.MaurerMachine
