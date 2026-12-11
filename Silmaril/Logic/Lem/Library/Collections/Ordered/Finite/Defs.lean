module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs
public import Silmaril.Logic.Lem.Library.Lists.Sorting.Defs

/-! # An opt-in interpretation of the function printed as HOL4 ARB -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered

open Classical in
/-- Use the same finite enumeration as the mathematical Isabelle profile.
The value on infinite sets is an explicit model choice. -/
noncomputable def finite : Arbitrary := fun _ p s =>
  if h : (Sets.elements s).Finite then Sets.ordered h p else []

/-- The set passed to `set_choose` by Isabelle's `ordered_list_of_set`.
Its members are insertion sorts of arbitrary duplicate-free enumerations. -/
def candidates {α : Type} (p : α → α → Bool) (s : Set α) : Set (List α) :=
  List.insertionSort (Lists.Sorting.R p) '' {xs | Sets.Enumerates s xs}

def strict {α : Type} (cmp : α → α → Ordering) (x y : α) := cmp x y == .lt
def weak {α : Type} (cmp : α → α → Ordering) (x y : α) := (cmp x y).isLE

/-- Both applications in the generated consumer share one function instance. -/
def setCompareBy {A : HOL.Pointed} (f : FunctionAt A) (cmp : A.carrier → A.carrier → Ordering)
    (s t : A.carrier → Bool) : Ordering :=
  List.compareLex cmp (f (strict cmp) s) (f (strict cmp) t)

end Silmaril.Logic.Lem.Library.Collections.Ordered
