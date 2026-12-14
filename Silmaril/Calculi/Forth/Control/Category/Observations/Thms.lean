module

public import Silmaril.Calculi.Forth.Control.Category.Thms
public import Silmaril.Calculi.Forth.Denotation.Thms
public import Silmaril.Calculi.Forth.Control.Alphabet.Defs
public import Silmaril.Calculi.Forth.Institution.Semantics.Thms

/-! # Reading successful SSA outputs from the Forth tree and its interpretations -/

public section
namespace Silmaril.Calculi.Forth.Control

open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open ForspControlCategory (Arrow Port)
open scoped Elgot.Nondet

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {xs : List (Cell α)} {s : W} {out : Store α W} {m n : Nat} {f : Arrow α W m n} {p : Program α Φ}

theorem term_tree (H : Exact rel input instr) (a : Tm Φ) :
    Denotation.Returns rel (Denotation.tree rules (.start (openCode (term a)) xs s)) (.ok out) ↔
      ∃ y t, Isotope.LambdaSSA.Semantics.Tm.Eval instr input a s y t ∧ out = ⟨.val y :: xs, t⟩ :=
  Denotation.returns_iff.trans (term_iff H a)

theorem region_tree (H : Exact rel input instr) (r : Region Φ) :
    Denotation.Returns rel (Denotation.tree rules (.start (openCode (region r)) xs s)) (.ok out) ↔
      ∃ k y t, Isotope.LambdaSSA.Semantics.Region.Eval instr input r s k y t ∧
        out = ⟨.jump k y :: xs, t⟩ :=
  Denotation.returns_iff.trans (region_iff H r)

/-- Applies to separately compiled stages by `Realizes.append`. -/
theorem Realizes.tree (hp : Realizes rel p f) (i : Port α W m) :
    Denotation.Returns rel (Denotation.tree rules (.start p (frame xs i).stack i.2.2)) (.ok out) ↔
      ∃ j, (i, j) ∈ f.rel ∧ out = frame xs j :=
  Denotation.returns_iff.trans (hp xs i out)

/-- Observe a monadic interpretation through an iteration-preserving map
to the powerset model. The map must realize the given primitive relation. -/
theorem Realizes.observed {M : Type → Type*} [Monad M] [LawfulMonad M]
    [Elgot.Iterate M] [Elgot.LawfulElgotMonad M] (hp : Realizes rel p f) (i : Port α W m)
    (φ : ForspElgot.IterHom M SetM) (h : Effects.HandlerM M (Cell α) (Prim Φ) W)
    (agree : (fun op st => φ.map (h op st)) = Denotation.relational rel) :
    Effects.Reply.ok out ∈ₘ φ.map (Denotation.code rules h p (frame xs i)) ↔
      ∃ j, (i, j) ∈ f.rel ∧ out = frame xs j :=
  (Denotation.observed_denote φ rules h rel agree _ _).trans (hp xs i out)

/-- The success part of the shared Forth program functor, at any suffix. -/
theorem Realizes.relational (hp : Realizes rel p f) (i : Port α W m) :
    (.ok (frame xs i), .ok out) ∈
      ((Institution.relationalSemantics (signature α Φ) rules rel).map (Institution.arrow p)).rel ↔
      ∃ j, (i, j) ∈ f.rel ∧ out = frame xs j :=
  (Institution.relational_ok (signature α Φ) rules rel p (frame xs i) _).trans (hp xs i out)

end Silmaril.Calculi.Forth.Control
