module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Thms

/-! # A typed HOL4 interpretation of Function_extra.THE -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Maybe

variable {O : TypeOps} (B : Library O) (fresh : O head = none)
  (A : Ty (pin B fresh).ops 0) {Γ : List (Ty (pin B fresh).ops 0)}

/-- The body of HOL4's COND_DEF at the option type. -/
def branch : Term (sig B fresh) Γ
    (.arr .bool (.arr (optionTy B fresh A) (.arr (optionTy B fresh A) (optionTy B fresh A)))) :=
  .lam _ (.lam _ (.lam _ (.choice hol4%[t a b ⊢
    fun x => (t = [.bool true] → x = a) ∧ (t = [.bool false] → x = b)])))

/-- HOL4's some_def tests existence and returns a selected witness. -/
def lifted : Term (sig B fresh) Γ (.arr (.arr A .bool) (optionTy B fresh A)) :=
  hol4%[fun p => [branch B fresh A] (∃ x, p x)
    ([someT B fresh A] [.choice (.var .here)]) [noneT B fresh A]]

/-- Filter the predicate before lifted choice. -/
def singletonTest : Term (sig B fresh) Γ (.arr (.arr A .bool) (.arr A .bool)) :=
  hol4%[fun p x => p x ∧ (∀ y, p y → x = y)]

def descriptionT : Term (sig B fresh) Γ (.arr (.arr A .bool) (optionTy B fresh A)) :=
  hol4%[fun p => [lifted B fresh A] ([singletonTest B fresh A] p)]

def descriptionLaw : Sentence (sig B fresh) :=
  hol4%[∀ p x, ([descriptionT B fresh A] p = [someT B fresh A] x) = ([singletonTest B fresh A] p x)]

def distinctLaw : Sentence (sig B fresh) :=
  hol4%[(∀ x y, ([someT B fresh A] x = [someT B fresh A] y) = (x = y)) ∧
    (∀ x, ([someT B fresh A] x = [noneT B fresh A]) = [.bool false])]

end Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
