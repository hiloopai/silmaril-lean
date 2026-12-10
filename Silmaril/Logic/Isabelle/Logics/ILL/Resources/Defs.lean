module

public import Silmaril.Logic.Isabelle.Logics.ILL.Calculus.Thms
public import Silmaril.Logic.Separation.Laws

/-! # Resource interpretation of the ILL rules other than context4b -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ILL

def signature : Separation.Signature := ⟨ℕ⟩
abbrev Model := Separation.Model signature

/-- Resource predicates over any of the native partial commutative monoids. -/
def denote (m : Model) : Formula → Set m.resource.carrier
  | .atom i => m.atom i
  | .tens a b => m.resource.sep (denote m a) (denote m b)
  | .limp a b => m.resource.wand (denote m a) (denote m b)
  | .bang a => {m.resource.unit} ∩ denote m a
  | .lconj a b => denote m a ∩ denote m b
  | .ldisj a b => denote m a ∪ denote m b
  | .zero => ∅
  | .top => Set.univ
  | .eye => {m.resource.unit}

def pack (m : Model) : Context → Set m.resource.carrier
  | [] => {m.resource.unit}
  | a :: g => m.resource.sep (denote m a) (pack m g)

/-- In `F :=: G`, G supplies F. Promotion records which resources have passed the ! check. -/
def sat (m : Model) : Judgment → Prop
  | .seq g a => pack m g ⊆ denote m a
  | .ctx f g => pack m g ⊆ pack m f
  | .prom g h a => pack m (g ++ h) ⊆ denote m a ∧ pack m h ⊆ {m.resource.unit}

/-- Structural translation to the existing separation-logic institution. -/
def assertion : Formula → Separation.Assertion signature
  | .atom i => .atom i
  | .tens a b => .sep (assertion a) (assertion b)
  | .limp a b => .wand (assertion a) (assertion b)
  | .bang a => .conj .emp (assertion a)
  | .lconj a b => .conj (assertion a) (assertion b)
  | .ldisj a b => .neg (.conj (.neg (assertion a)) (.neg (assertion b)))
  | .zero => .conj .emp (.neg .emp)
  | .top => .neg (.conj .emp (.neg .emp))
  | .eye => .emp

def antecedent : Context → Separation.Assertion signature
  | [] => .emp
  | a :: g => .sep (assertion a) (antecedent g)

/-- Promotion has two obligations. Ordinary sequents and context judgments have one. -/
def obligations : Judgment → List (Separation.BaseSentence signature)
  | .seq g a => [⟨antecedent g, assertion a⟩]
  | .ctx f g => [⟨antecedent g, antecedent f⟩]
  | .prom g h a => [⟨antecedent (g ++ h), assertion a⟩, ⟨antecedent h, .emp⟩]

/-- Natural-number resources, composed by addition. -/
def counting : Separation.Resource where
  carrier := ℕ
  unit := 0
  join a b c := a + b = c
  functional h h' := h.symm.trans h'
  unit_join _ _ := by simp
  comm _ _ _ := by rw [Nat.add_comm]
  assoc _ _ _ _ := by simp [Nat.add_assoc]

def tokens : Model := ⟨counting, fun i => {i}⟩

end Silmaril.Logic.Isabelle.Logics.ILL
