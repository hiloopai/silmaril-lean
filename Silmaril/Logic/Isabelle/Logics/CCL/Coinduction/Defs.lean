module

public import Silmaril.Logic.Isabelle.Logics.CCL.Adequacy.Thms

/-! # Finite relations for the Isabelle/CCL coinduction rule -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

/-- A finite witness set is an ordinary term of the Set.thy language. -/
def SetExp.finite : List Term → SetExp
  | [] => .empty
  | t :: ts => .cup (.singleton t) (.finite ts)

/-- Check one row of a finite (bi)simulation for recursive data. Bottom on
the left suffices for order. For equality both sides must be bottom. -/
inductive Progress (both : Bool) (rows : List Term) : Term → Prop where
  | bot {t} : (both = true → t = .bot) → Progress both rows (.pair .bot t)
  | bit {s t b} : Eval s (.bit b) → Eval t (.bit b) → Progress both rows (.pair s t)
  | pair {s t x y x' y'} : Eval s (.pair x y) → Eval t (.pair x' y') →
      .pair x x' ∈ rows → .pair y y' ∈ rows → Progress both rows (.pair s t)

/-- A finite graph of possibly infinite lazy data. A divergent leaf is
represented by explicit bottom and every pair points back into the graph. -/
inductive Node (states : List Term) : Term → Prop where
  | bot : Node states .bot
  | bit {s b} : Eval s (.bit b) → Node states s
  | pair {s x y} : Eval s (.pair x y) → x ∈ states → y ∈ states → Node states s

def Regular (states : List Term) := ∀ s ∈ states, Node states s

end Silmaril.Logic.Isabelle.Logics.CCL
