module

import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Lean.Util.CollectAxioms

/-! # Identity of anonymous scalar symbols in the source adapter -/

namespace Silmaril.Logic.Lem.Library.Scalar
open Core Elaboration

private abbrev base := TypeModel.unit
private def w := World.start (Adapter.rules .hol base) (types base)
private def c {s} (x : Sym s) : w.frag.Const s := .inr ⟨.inl x, rfl⟩
private def same {s} (x y : Sym s) := (w.symbolEq s (c x) (c y)).isSome

example : same (.numeral 49) (.numeral 49) := by decide +kernel
example : same (.numeral 49) (.numeral 48) = false := by decide +kernel
example : same (.string [0, 255]) (.string [0, 255]) := by decide +kernel
example : same (.string [0, 255]) (.string [255, 0]) = false := by decide +kernel
example : same (.char 255) (.char 254) = false := by decide +kernel
example : same (.bit true) (.bit false) = false := by decide +kernel

example {s t} (e : s = t) (x y : Sym s) :
    (symbolEq t (e ▸ x) (e ▸ y)).isSome ↔ x = y := by cases e; exact symbolEq_iff _ _ _

-- Different operations at one scheme and conversions to different
-- source types represented by Nat must remain distinct.
example : same (.external (.arithmetic .integer .add)) (.external (.arithmetic .integer .minus)) = false :=
  by decide +kernel
example : (Sym.same? (.external (.fromNumeral .nat)) (.external (.fromNumeral .natural))).isNone :=
  by decide +kernel

example {D T} (h : types D ≠ T) (s) :
    IsEmpty (((Adapter.rules .hol D).basis T).frag.Const s) := ⟨fun x => h x.property⟩

-- The observations remain available, and the other summand remains opaque.
private def addition : Bool :=
  match w.observe _ (c (.external (.arithmetic .integer .add))) with
  | .integer _ .add .. => true
  | _ => false

private def neg : w.frag.Const ⟨0, Boolean.Op.neg.ty⟩ := .inr ⟨.inr (.op .neg), rfl⟩
example : addition && (w.symbolEq _ neg neg).isNone := by decide +kernel

run_elab do
  for ax in ← Lean.collectAxioms ``symbolEq_iff do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "symbolEq_iff depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Library.Scalar
