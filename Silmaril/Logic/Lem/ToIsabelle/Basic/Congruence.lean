module

public import Silmaril.Logic.Isabelle.HOL.Native.Derivation
public import Silmaril.Logic.Isabelle.HOL.Native.Product.Thms
public import Silmaril.Logic.HOLLight.Consistency
import Mathlib.Tactic.DSimpPercent

@[expose] public section

/-! # A schematic proof for the common-left product comparison -/

namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Example

open HOLLight
open Isabelle.HOL.Native
open scoped Silmaril.Logic.Isabelle.HOL.Native Silmaril.Logic.Isabelle.HOL.Shallow

abbrev sign : Institution.Metatheory.HolSig := ⟨initialSignature⟩

def left := dsimp% only [Shallow.Quote.app]
  let a : (Ty.var 0).WellFormed sign.sig.tyOps := trivial
  let b : (Ty.var 1).WellFormed sign.sig.tyOps := trivial
  let x := Shallow.Quote.fvar.{0} (sig := sign.sig) (Γ := []) 2 a
  (Product.pairQuote a b).app x

def right (n : Nat) :=
  Shallow.Quote.fvar.{0} (sig := sign.sig) (Γ := []) (A := .var 1) n trivial

def result := dsimp% only [Isabelle.HOL.Shallow.Quote.trueprop, Shallow.Quote.equal, Shallow.Quote.app]
  isa_prop% (left.app (right 1) =ᵢ left.app (right 0))

def premise := dsimp% only [Isabelle.HOL.Shallow.Quote.trueprop]
  isa_prop% (right 1 =ᵢ right 0)

/-- No product axiom or global premise. The local premise is equality of
the two right components. The result type is a function type. -/
def proof :
    Isabelle.Derivation.Proof (theory.obj sign) ∅ [] [premise.formula] result.formula :=
  argCong includes left.typing (right 1).typing (right 0).typing (.hyp premise.wf (.head _))

variable (A B : Carrier.{0}) (x : A) (y z : B)

noncomputable def names : FreeEnv Model.standard (Carrier.assignment [A, B])
  | 2, .var 0 => x
  | 1, .var 1 => y
  | 0, .var 1 => z
  | _, a => Classical.choice (Value Model.standard (Carrier.assignment [A, B]) a).property

def atPair (φ : Isabelle.Pure.Formula) : Prop :=
  Isabelle.Pure.Holds (Isabelle.HOL.expand (S := sign) Model.standard)
    (Carrier.assignment [A, B]) (names A B x y z) (fun _ => False) .empty φ

theorem premise_iff : atPair A B x y z premise.formula ↔ y = z :=
  (premise.holds _ _ _ _ _).trans (Carrier.truth_eq _ _)

theorem result_iff : atPair A B x y z result.formula ↔ (x, y) = (x, z) :=
  ((result.holds _ _ _ _ _).trans (Carrier.truth_eq _ _)).trans
    ((Product.rep_inj A B x y x z).trans (by simp))

/-- Interpret the tree at these arbitrary argument carriers. -/
theorem proved (h : y = z) : atPair A B x y z result.formula :=
  proof.derives.sound _ (fun φ k => k.elim (expand_models Model.standard φ) False.elim)
    _ _ _ _ (by rw [List.forall_mem_singleton]; exact (premise_iff A B x y z).mpr h)

end Silmaril.Logic.Lem.ToIsabelle.Basic.Example
