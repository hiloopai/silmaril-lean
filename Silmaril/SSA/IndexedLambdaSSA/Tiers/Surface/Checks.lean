module

import Silmaril.SSA.IndexedLambdaSSA.Tiers.Surface.Thms

/-! # A projection whose binary expansion forgets the declared arity -/

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Surface.Checks

open CategoryTheory Silmaril.Isotope
open Isotope.Institution (InstrSig)
open Theory

private def sig : InstrSig (Ty Unit) Bool :=
  @InstrSig.mk _ _ Bool ⟨fun _ => .unit, fun _ => .unit⟩ ⟨id⟩

private def ix {k : Nat} : Spelling .mixed k := .indexed (.inr rfl)
private def two : Spelling .mixed 2 := .binary (by decide)
private abbrev Γ : Ctx Empty (Ty Unit) := .nil
private abbrev idx : TypingIndex (Ty Unit) := ⟨1, .snoc .nil (.product .unit .unit), .unit⟩

/-- Reading field zero of a declared triple only inspects the outer pair. -/
private def wrong : Seq.Side .mixed Γ sig idx :=
  Seq.select ⟨.get ix (0 : Fin 3) (.bv 0), trivial⟩ (.let₂ .bv .bv)

private def right : Seq.Checked .mixed Γ sig idx :=
  ⟨Seq.select ⟨.get two (0 : Fin 2) (.bv 0), trivial⟩ (.let₂ .bv .bv),
    .get (fun _ => Ty.unit) .bv⟩

example : wrong.native = right.val.native := rfl

private theorem type_zero {B : Ty Unit} (h : Iter.Typed Γ idx.bound (.bv (p := .mixed) (Φ := sig.Instr) 0) B) :
    B = .product .unit .unit := by cases h; rfl

example (B : Ty Unit) : ¬ Iter.Typed Γ idx.bound wrong.term.val B := by
  intro h
  cases h with
  | get A hx => cases (Ty.product.inj (type_zero hx)).2

example : (Seq.split .mixed Γ sig idx).classOf wrong = (Seq.split .mixed Γ sig idx).classOf right.val :=
  (Selected.class_eq_iff _ _).mpr rfl

private abbrev result : TypingIndex (Ty Unit) := ⟨0, .nil, .unit⟩

/-- A unary switch binds a nullary tuple once. -/
private def singleton : Case.Checked .mixed Γ sig result :=
  ⟨Case.select ⟨.matchSum ix (.tuple ix Fin.elim0) (fun _ : Fin 1 => .bv 0),
      rfl, (fun i => i.elim0), fun _ => trivial⟩ (.let₁ .unit .bv),
    .matchSum (fun _ => Ty.unit) (.tuple Fin.elim0 (fun i => i.elim0)) (fun _ => .bv)⟩

example : singleton.toIter.term = singleton.val.term.val := rfl

/-- The spelling of the binary projection survives both tier inclusions. -/
example : right.toCase.toIter.term = right.val.term.val := rfl

/-- Checking the spelling is compatible with a change in primitive endpoint notation. -/
example (p q : Profile) :
    Signatures.reindex p (Case.Checked.algebra p Γ) ≅
      ((Signatures.equivalence p Unit Bool).trans (Signatures.equivalence q Unit Bool).symm).functor ⋙
        Signatures.reindex q (Case.Checked.algebra q Γ) :=
  Signatures.compare p q (Case.Checked.algebraIso p Γ ≪≫ (Case.Checked.algebraIso q Γ).symm)

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Surface.Checks
