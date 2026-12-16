module

public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Finset.Union

/-! Generator replacement for the two effect languages of Neel Krishnaswami,
*ssa-v2*, notes/lab-assertions.md §§1.5 and 7 (H3). -/

@[expose] public section

namespace SSA.Ref.ImplementationDerivations.Generators

variable {α β : Type}

/-- Compare generators under a fixed precondition, allowing a wildcard
on the right. No decidability requirement on the comparison. -/
def Covered (R : α → α → Prop) (s t : Finset α) : Prop :=
  ∀ a ∈ s, ∃ b ∈ t, R a b

/-- A finite set of actions is translated by finite union. A wildcard
must itself be assigned a finite image. -/
def actions [DecidableEq β] (h : α → Finset β) (s : Finset α) : Finset β :=
  s.biUnion h

/-- A source word contributes the product of its generator languages,
in order. The empty word contributes the language of the empty word. -/
def language (h : α → Language β) (L : Language α) : Language β :=
  {w | ∃ x ∈ L, w ∈ (x.map h).prod}

/-- Replace each letter by an entire regular expression. -/
def regex (h : α → RegularExpression β) : RegularExpression α → RegularExpression β
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => h a
  | .plus x y => .plus (regex h x) (regex h y)
  | .comp x y => .comp (regex h x) (regex h y)
  | .star x => .star (regex h x)

end SSA.Ref.ImplementationDerivations.Generators
