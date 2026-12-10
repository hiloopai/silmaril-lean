module

public import Silmaril.Logic.Isabelle.Logics.ILL.Defs

/-! # Independent multiplicity conditions for the released ILL judgments -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ILL.Inventory

def Plain (p : Formula) := ∀ b, p ≠ .bang b

/-- The right block must account for every plain formula required on the
left. Surplus copies of a plain formula on the left require its bang on the
right. Bang multiplicities themselves are unconstrained in the release. -/
def accounts (p : Formula) (f g : Context) : Prop :=
  Plain p → g.count p ≤ f.count p ∧ (.bang p ∉ g → f.count p = g.count p)

def observes (p : Formula) : Judgment → Prop
  | .seq _ _ => True
  | .ctx f g => accounts p f g
  | .prom _ h _ => ∀ a ∈ h, ∃ b, a = .bang b

def banged : Formula → Bool
  | .bang _ => true
  | _ => false

/-- Decide derivability with no external assumptions. Only formulas present
in one of the two blocks can have nonzero multiplicity. -/
def check : Judgment → Bool
  | .seq _ _ => true
  | .ctx f g => (f ++ g).all fun p => banged p ||
      decide (g.count p ≤ f.count p ∧ (.bang p ∉ g → f.count p = g.count p))
  | .prom _ h _ => h.all banged

end Silmaril.Logic.Isabelle.Logics.ILL.Inventory
