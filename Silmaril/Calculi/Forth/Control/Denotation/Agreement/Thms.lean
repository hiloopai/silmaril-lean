module

public import Silmaril.Calculi.Forth.Control.Denotation.Loop.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Agreement.Regions

/-!
# Denotational agreement of the λSSA compiler

With the minimal handler, compiled code has the source denotation with its
result pushed onto the caller's stack. These equalities hold for arbitrary
stateful instructions in a lawful complete Elgot monad.
-/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation

open Elgot Isotope Isotope.LambdaSSA.Semantics
open LambdaSSA (Tm Region)
open Forth.Denotation (code)

universe v
variable {α Φ W : Type} {n : Nat} {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (input : Env α) (instr : Erasure.Primitive (StateT W m) Φ α)

/-! ## Inside a local frame -/

theorem term_framed (a : Tm Φ) (vs : List (Value α)) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (term a) ⟨.frame vs :: xs, w⟩ =
      ((Erasure.term bad instr (context input vs) a).run w >>= pure ∘ valued (.frame vs :: xs)) :=
  Proofs.termFramed input instr a vs xs w

theorem region_framed (r : Region Φ) (vs : List (Value α)) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (region r) ⟨.frame vs :: xs, w⟩ =
      ((Erasure.region bad bad instr (context input vs) r).run w >>=
        pure ∘ tagged (.frame vs :: xs)) :=
  Proofs.regionFramed input instr r vs xs w

/-- The selected block sees the payload at slot zero above the captured locals. -/
theorem route_eq (bs : Fin n → Region Φ) (i : Fin n) (x : Value α)
    (vs : List (Value α)) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (route (fun j => region (bs j)))
      ⟨.jump i.val x :: .frame vs :: xs, w⟩ =
      ((Erasure.region bad bad instr (extend (context input vs) x) (bs i)).run w >>=
        pure ∘ tagged (.frame vs :: xs)) := by
  rw [Proofs.routeScope]
  exact Proofs.bindOne (Proofs.regionFramed input instr (bs i)) x vs xs w

/-! ## Public calling conventions -/

theorem term_eq (a : Tm Φ) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (openCode (term a)) ⟨xs, w⟩ =
      ((Erasure.term bad instr input a).run w >>= pure ∘ valued xs) :=
  Proofs.opening (Proofs.termFramed input instr a [] xs w)

theorem region_eq (r : Region Φ) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (openCode (region r)) ⟨xs, w⟩ =
      ((Erasure.region bad bad instr input r).run w >>= pure ∘ tagged xs) :=
  Proofs.opening (cell := fun p : Interaction.Transfer α => .jump p.1 p.2)
    (Proofs.regionFramed input instr r [] xs w)

theorem entry_eq (r : Region Φ) (x : Value α) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (entry r) ⟨.val x :: xs, w⟩ =
      ((Erasure.region bad bad instr (extend input x) r).run w >>= pure ∘ tagged xs) :=
  Proofs.taking (cell := fun p : Interaction.Transfer α => .jump p.1 p.2)
    (Proofs.bindOne (Proofs.regionFramed input instr r) x [] xs w)

/-- A valid entry tag selects its region. Outgoing tags need not be bounded. -/
theorem compile_eq (bs : Fin n → Region Φ) (i : Fin n) (x : Value α) (xs : List (Cell α)) (w : W) :
    code rules (minimal input instr) (compile bs) ⟨.jump i.val x :: xs, w⟩ =
      ((Erasure.region bad bad instr (extend input x) (bs i)).run w >>= pure ∘ tagged xs) :=
  Proofs.taking (cell := fun p : Interaction.Transfer α => .jump p.1 p.2)
    (route_eq input instr bs i x [] xs w)

end Silmaril.Calculi.Forth.Control.Denotation
