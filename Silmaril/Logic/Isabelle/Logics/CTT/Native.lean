module

public import Silmaril.Logic.Isabelle.Logics.CTT.Presentation
public import Silmaril.Logic.TypeTheory.ExtensionalMLTT.Finite.Soundness.Thms

@[expose] public section

/-! # The common language of annotated CTT and native extensional MLTT -/

namespace Silmaril.Logic.Isabelle.Logics.CTT.Native

open Silmaril.Logic.TypeTheory.ExtensionalMLTT

/-- A structural relation, indexed by the CTT telescope, native names and
number of enclosing binders. Native identity types ignore the carrier in
their denotation, so we require endpoint typing as in EqF. -/
inductive Rep (xs : List String) :
    List (Ty true) → {k : ℕ} → {s : Kind} → Expr true s → ETm k → Prop where
  | bv {Γ k} (i : Fin k) : Rep xs Γ (.var i.val) (.bv i)
  | fv {Γ k n x} (h : xs[n]? = some x) : Rep xs Γ (.var (n + k)) (.fv x : ETm k)
  | nat {Γ k} : Rep xs Γ .nat (.nats : ETm k)
  | empty {Γ k} : Rep xs Γ .empty (.empty : ETm k)
  | unit {Γ k} : Rep xs Γ .unit (.unit : ETm k)
  | tt {Γ k} : Rep xs Γ .tt (.star : ETm k)
  | zero {Γ k} : Rep xs Γ .zero (.zero : ETm k)
  | succ {Γ k a} {x : ETm k} : Rep xs Γ a x → Rep xs Γ (.succ a) (.succ x)
  | pi {Γ k A B} {X : ETm k} {Y : ETm (k + 1)} :
      Rep xs Γ A X → Rep xs (A :: Γ) B Y → Rep xs Γ (.pi A B) (.pi X Y)
  | sigma {Γ k A B} {X : ETm k} {Y : ETm (k + 1)} :
      Rep xs Γ A X → Rep xs (A :: Γ) B Y → Rep xs Γ (.sigma A B) (.sigma X Y)
  | abs {Γ k A b} {X : ETm k} {y : ETm (k + 1)} :
      Rep xs Γ A X → Rep xs (A :: Γ) b y → Rep xs Γ (.abs A b) (.abs X y)
  | app {Γ k f a} {x y : ETm k} :
      Rep xs Γ f x → Rep xs Γ a y → Rep xs Γ (.app f a) (.app x y)
  | pair {Γ k a b} {x y : ETm k} :
      Rep xs Γ a x → Rep xs Γ b y → Rep xs Γ (.pair a b) (.pair x y)
  | fst {Γ k a} {x : ETm k} : Rep xs Γ a x → Rep xs Γ a.fst (.fst x)
  | snd {Γ k a} {x : ETm k} : Rep xs Γ a x → Rep xs Γ a.snd (.snd x)
  | id {Γ k A a b} {X x y : ETm k} :
      Rep xs Γ A X → Rep xs Γ a x → Rep xs Γ b y →
      (system true true).derives [] (.elem Γ a A) →
      (system true true).derives [] (.elem Γ b A) →
      Rep xs Γ (.id A a b) (.id X x y)
  | refl {Γ k} {a : Term true} {x : ETm k} : Rep xs Γ a x → Rep xs Γ .eq (.refl x)
  | absurd {Γ k a} {C : Ty true} {X x : ETm k} :
      Rep xs Γ C X → Rep xs Γ a x → Rep xs Γ (.contr a) (.absurd X x)
  | natrec {Γ k n a b} {C : Ty true} {X y : ETm (k + 1)} {x m : ETm k} :
      Rep xs (.nat :: Γ) C X → Rep xs (.nat :: Γ) b y → Rep xs Γ a x → Rep xs Γ n m →
      Rep xs Γ (.recN n a (.app (b.rename Nat.succ) (.var 0))) (.natrec X y x m)

/-- Pairwise distinct names let every de Bruijn assignment extend to a
named assignment, and vice versa. -/
inductive Context : List String → List (Ty true) → ECtx → Prop where
  | nil : Context [] [] .nil
  | cons {xs Γ Δ x A X} : Context xs Γ Δ → x ∉ xs → Rep xs Γ A X →
      Context (x :: xs) (A :: Γ) (Δ.cons x X)

/-- Typed equality (including diagonal membership) over corresponding contexts. -/
inductive Corresponds : Judgment true → EJdg → Prop where
  | eqelem {xs Γ Δ A X a x b y} : Context xs Γ Δ → Rep xs Γ A X → Rep xs Γ a x →
      Rep xs Γ b y → Corresponds (.eqelem Γ a b A) ⟨Δ, X, x, y⟩
  | elem {xs Γ Δ A X a x} : Context xs Γ Δ → Rep xs Γ A X → Rep xs Γ a x →
      Corresponds (.elem Γ a A) ⟨Δ, X, x, x⟩

def numeral {k : ℕ} : ℕ → ETm k
  | 0 => .zero
  | n + 1 => .succ (numeral n)

end Silmaril.Logic.Isabelle.Logics.CTT.Native
