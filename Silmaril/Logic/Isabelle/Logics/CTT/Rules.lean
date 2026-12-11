module

public import Silmaril.Logic.Isabelle.Logics.CTT.Syntax

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.CTT

/-- The labels follow CTT.thy, with underscores removed. -/
inductive Rule where
  | var | weak | reflRed | redIfEqual | transRed
  | reflType | reflElem | symType | symElem | transType | transElem | equalTypes | equalTypesL
  | substType | substTypeL | substElem | substElemL
  | NF | NI0 | NISucc | NISuccL | NE | NEL | NC0 | NCSucc | zeroNeSucc
  | ProdF | ProdFL | ProdI | ProdIL | ProdE | ProdEL | ProdC | ProdC2
  | SumF | SumFL | SumI | SumIL | SumE | SumEL | SumC
  | PlusF | PlusFL | PlusIInl | PlusIInlL | PlusIInr | PlusIInrL | PlusE | PlusEL | PlusCInl
  | PlusCInr
  | EqF | EqFL | EqI | EqE | EqC | FF | FE | FEL | TF | TI | TE | TEL | TC
  deriving DecidableEq

open Judgment in
/-- All primitive judgment rules of CTT.thy in variable telescopes. When
`red` is false no simplification fact can be used to extend a typed equality.
Only the four lambda rules inspect the domain-annotation switch `w`. -/
inductive Step (w red : Bool) : Rule → List (Judgment w) → Judgment w → Prop where
  -- Telescope assumptions and simplification
  | var {Γ A} : Step w red .var [] (elem (A :: Γ) (.var 0) (A.rename Nat.succ))
  | weak {B j} : Step w red .weak [j] (j.weaken B)
  | reflRed {Γ a} : Step w red .reflRed [] (reduce Γ a a)
  | redIfEqual {Γ A a b} : Step w red .redIfEqual [eqelem Γ a b A] (reduce Γ a b)
  | transRed {Γ A a b c} (h : red = true) : Step w red .transRed [eqelem Γ a b A, reduce Γ b c]
      (eqelem Γ a c A)
  -- Typed equality, conversion and dependent substitution
  | reflType {Γ A} : Step w red .reflType [form Γ A] (eqtype Γ A A)
  | reflElem {Γ A a} : Step w red .reflElem [elem Γ a A] (eqelem Γ a a A)
  | symType {Γ A B} : Step w red .symType [eqtype Γ A B] (eqtype Γ B A)
  | symElem {Γ A a b} : Step w red .symElem [eqelem Γ a b A] (eqelem Γ b a A)
  | transType {Γ A B C} : Step w red .transType [eqtype Γ A B, eqtype Γ B C] (eqtype Γ A C)
  | transElem {Γ A a b c} : Step w red .transElem [eqelem Γ a b A, eqelem Γ b c A] (eqelem Γ a c A)
  | equalTypes {Γ A B a} : Step w red .equalTypes [elem Γ a A, eqtype Γ A B] (elem Γ a B)
  | equalTypesL {Γ A B a b} : Step w red .equalTypesL [eqelem Γ a b A, eqtype Γ A B]
      (eqelem Γ a b B)
  | substType {Γ A B a} : Step w red .substType [elem Γ a A, form (A :: Γ) B] (form Γ (B.one a))
  | substTypeL {Γ A B D a c} : Step w red .substTypeL [eqelem Γ a c A, eqtype (A :: Γ) B D]
      (eqtype Γ (B.one a) (D.one c))
  | substElem {Γ A B a b} : Step w red .substElem [elem Γ a A, elem (A :: Γ) b B]
      (elem Γ (b.one a) (B.one a))
  | substElemL {Γ A B a b c d} : Step w red .substElemL [eqelem Γ a c A, eqelem (A :: Γ) b d B]
      (eqelem Γ (b.one a) (d.one c) (B.one a))
  -- Natural numbers
  | NF {Γ} : Step w red .NF [] (form Γ .nat)
  | NI0 {Γ} : Step w red .NI0 [] (elem Γ .zero .nat)
  | NISucc {Γ a} : Step w red .NISucc [elem Γ a .nat] (elem Γ (.succ a) .nat)
  | NISuccL {Γ a b} : Step w red .NISuccL [eqelem Γ a b .nat] (eqelem Γ (.succ a) (.succ b) .nat)
  | NE {Γ C p a b} : Step w red .NE
      [elem Γ p .nat,
       elem Γ a (C.one .zero),
       elem (C :: .nat :: Γ) b (C.fibre 2 (.succ (.var 1)))]
      (elem Γ (.recN p a b) (C.one p))
  | NEL {Γ C p q a b c d} : Step w red .NEL
      [eqelem Γ p q .nat,
       eqelem Γ a c (C.one .zero),
       eqelem (C :: .nat :: Γ) b d (C.fibre 2 (.succ (.var 1)))]
      (eqelem Γ (.recN p a b) (.recN q c d) (C.one p))
  | NC0 {Γ C a b} : Step w red .NC0
      [elem Γ a (C.one .zero), elem (C :: .nat :: Γ) b (C.fibre 2 (.succ (.var 1)))]
      (eqelem Γ (.recN .zero a b) a (C.one .zero))
  | NCSucc {Γ C p a b} : Step w red .NCSucc
      [elem Γ p .nat,
       elem Γ a (C.one .zero),
       elem (C :: .nat :: Γ) b (C.fibre 2 (.succ (.var 1)))]
      (eqelem Γ (.recN (.succ p) a b) (b.two p (.recN p a b)) (C.one (.succ p)))
  | zeroNeSucc {Γ a} : Step w red .zeroNeSucc [elem Γ a .nat, eqelem Γ .zero (.succ a) .nat]
      (elem Γ .zero .empty)
  -- Dependent products
  | ProdF {Γ A B} : Step w red .ProdF [form Γ A, form (A :: Γ) B] (form Γ (.pi A B))
  | ProdFL {Γ A B C D} : Step w red .ProdFL [eqtype Γ A C, eqtype (A :: Γ) B D]
      (eqtype Γ (.pi A B) (.pi C D))
  | ProdI {Γ A B b} : Step w red .ProdI [form Γ A, elem (A :: Γ) b B]
      (elem Γ (Expr.fn A b) (.pi A B))
  | ProdIL {Γ A B b c} : Step w red .ProdIL [form Γ A, eqelem (A :: Γ) b c B]
      (eqelem Γ (Expr.fn A b) (Expr.fn A c) (.pi A B))
  | ProdE {Γ A B p a} : Step w red .ProdE [elem Γ p (.pi A B), elem Γ a A]
      (elem Γ (.app p a) (B.one a))
  | ProdEL {Γ A B p q a b} : Step w red .ProdEL [eqelem Γ p q (.pi A B), eqelem Γ a b A]
      (eqelem Γ (.app p a) (.app q b) (B.one a))
  | ProdC {Γ A B a b} : Step w red .ProdC [elem Γ a A, elem (A :: Γ) b B]
      (eqelem Γ (.app (Expr.fn A b) a) (b.one a) (B.one a))
  | ProdC2 {Γ A B p} : Step w red .ProdC2 [elem Γ p (.pi A B)]
      (eqelem Γ (Expr.fn A (.app (p.rename Nat.succ) (.var 0))) p (.pi A B))
  -- Dependent sums
  | SumF {Γ A B} : Step w red .SumF [form Γ A, form (A :: Γ) B] (form Γ (.sigma A B))
  | SumFL {Γ A B C D} : Step w red .SumFL [eqtype Γ A C, eqtype (A :: Γ) B D]
      (eqtype Γ (.sigma A B) (.sigma C D))
  | SumI {Γ A B a b} : Step w red .SumI [elem Γ a A, elem Γ b (B.one a)]
      (elem Γ (.pair a b) (.sigma A B))
  | SumIL {Γ A B a b c d} : Step w red .SumIL [eqelem Γ a c A, eqelem Γ b d (B.one a)]
      (eqelem Γ (.pair a b) (.pair c d) (.sigma A B))
  | SumE {Γ A B} {C : Ty w} {p c} : Step w red .SumE
      [elem Γ p (.sigma A B), elem (B :: A :: Γ) c (C.fibre 2 (.pair (.var 1) (.var 0)))]
      (elem Γ (.split p c) (C.one p))
  | SumEL {Γ A B} {C : Ty w} {p q c d} : Step w red .SumEL
      [eqelem Γ p q (.sigma A B), eqelem (B :: A :: Γ) c d (C.fibre 2 (.pair (.var 1) (.var 0)))]
      (eqelem Γ (.split p c) (.split q d) (C.one p))
  | SumC {Γ A B} {C : Ty w} {a b c} : Step w red .SumC
      [elem Γ a A, elem Γ b (B.one a), elem (B :: A :: Γ) c (C.fibre 2 (.pair (.var 1) (.var 0)))]
      (eqelem Γ (.split (.pair a b) c) (c.two a b) (C.one (.pair a b)))
  -- Binary disjoint sums
  | PlusF {Γ A B} : Step w red .PlusF [form Γ A, form Γ B] (form Γ (.plus A B))
  | PlusFL {Γ A B C D} : Step w red .PlusFL [eqtype Γ A C, eqtype Γ B D]
      (eqtype Γ (.plus A B) (.plus C D))
  | PlusIInl {Γ A B a} : Step w red .PlusIInl [elem Γ a A, form Γ B] (elem Γ (.inl a) (.plus A B))
  | PlusIInlL {Γ A B a c} : Step w red .PlusIInlL [eqelem Γ a c A, form Γ B]
      (eqelem Γ (.inl a) (.inl c) (.plus A B))
  | PlusIInr {Γ A B b} : Step w red .PlusIInr [form Γ A, elem Γ b B] (elem Γ (.inr b) (.plus A B))
  | PlusIInrL {Γ A B b d} : Step w red .PlusIInrL [form Γ A, eqelem Γ b d B]
      (eqelem Γ (.inr b) (.inr d) (.plus A B))
  | PlusE {Γ A B} {C : Ty w} {p c d} : Step w red .PlusE
      [elem Γ p (.plus A B),
       elem (A :: Γ) c (C.fibre 1 (.inl (.var 0))),
       elem (B :: Γ) d (C.fibre 1 (.inr (.var 0)))]
      (elem Γ (.casesSum p c d) (C.one p))
  | PlusEL {Γ A B} {C : Ty w} {p q c d e f} : Step w red .PlusEL
      [eqelem Γ p q (.plus A B),
       eqelem (A :: Γ) c e (C.fibre 1 (.inl (.var 0))),
       eqelem (B :: Γ) d f (C.fibre 1 (.inr (.var 0)))]
      (eqelem Γ (.casesSum p c d) (.casesSum q e f) (C.one p))
  | PlusCInl {Γ A B} {C : Ty w} {a c d} : Step w red .PlusCInl
      [elem Γ a A,
       elem (A :: Γ) c (C.fibre 1 (.inl (.var 0))),
       elem (B :: Γ) d (C.fibre 1 (.inr (.var 0)))]
      (eqelem Γ (.casesSum (.inl a) c d) (c.one a) (C.one (.inl a)))
  | PlusCInr {Γ A B} {C : Ty w} {b c d} : Step w red .PlusCInr
      [elem Γ b B,
       elem (A :: Γ) c (C.fibre 1 (.inl (.var 0))),
       elem (B :: Γ) d (C.fibre 1 (.inr (.var 0)))]
      (eqelem Γ (.casesSum (.inr b) c d) (d.one b) (C.one (.inr b)))
  -- Extensional equality type, empty type and unit type
  | EqF {Γ A a b} : Step w red .EqF [form Γ A, elem Γ a A, elem Γ b A] (form Γ (.id A a b))
  | EqFL {Γ A B a b c d} : Step w red .EqFL [eqtype Γ A B, eqelem Γ a c A, eqelem Γ b d A]
      (eqtype Γ (.id A a b) (.id B c d))
  | EqI {Γ A a b} : Step w red .EqI [eqelem Γ a b A] (elem Γ .eq (.id A a b))
  | EqE {Γ A p a b} : Step w red .EqE [elem Γ p (.id A a b)] (eqelem Γ a b A)
  | EqC {Γ A p a b} : Step w red .EqC [elem Γ p (.id A a b)] (eqelem Γ p .eq (.id A a b))
  | FF {Γ} : Step w red .FF [] (form Γ .empty)
  | FE {Γ C p} : Step w red .FE [elem Γ p .empty, form Γ C] (elem Γ (.contr p) C)
  | FEL {Γ C p q} : Step w red .FEL [eqelem Γ p q .empty, form Γ C]
      (eqelem Γ (.contr p) (.contr q) C)
  | TF {Γ} : Step w red .TF [] (form Γ .unit)
  | TI {Γ} : Step w red .TI [] (elem Γ .tt .unit)
  | TE {Γ} {C : Ty w} {p c} : Step w red .TE [elem Γ p .unit, elem Γ c (C.one .tt)]
      (elem Γ c (C.one p))
  | TEL {Γ} {C : Ty w} {p q c d} : Step w red .TEL [eqelem Γ p q .unit, eqelem Γ c d (C.one .tt)]
      (eqelem Γ c d (C.one p))
  | TC {Γ p} : Step w red .TC [elem Γ p .unit] (eqelem Γ p .tt .unit)

def system (w red : Bool) : Silmaril.Consequence.DerivationSystem (Judgment w) :=
  ⟨Rule, Step w red⟩

end Silmaril.Logic.Isabelle.Logics.CTT
