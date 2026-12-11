module

import all Silmaril.Logic.Lem.Directives.Readback.Options
meta import Silmaril.Logic.Lem.Directives.Readback.Options
import all Silmaril.Logic.Lem.Directives.Readback.Fractions
meta import Silmaril.Logic.Lem.Directives.Readback.Fractions
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Boundary checks at original prover sites -/

namespace Silmaril.Logic.Lem.Directives.Readback.Tests
open Core Library.Numbers Rational.Examples
open scoped Shallow Core
set_option maxRecDepth 65536

private def types := lem_files% ["num.lem" => "
type int
declare isabelle target_rep type int = `int`
declare hol      target_rep type int = `int`
type integer
declare isabelle target_rep type integer = `int`
declare hol      target_rep type integer = `int`
type rational
declare isabelle target_rep type rational = `rat`
declare hol      target_rep type rational = `rat`"]

variable (p : Library.Numbers.Profile) (s : p.choice Rat)
private def build := (types.link (policy p s) D (hooks p s) (by cases p <;> lem_rfl)).development

private def sourceInt := (Readback.selected (build p s)).findSome? fun site =>
  (site.type? Fractions.names Library.Scalar.int Library.Scalar.integer ["int"]).map Subtype.val

private def pair := (sourceInt p s).get (by cases p <;> lem_rfl)

example : (pair p s).Coordinates D Emitted.Native.D := Equiv.refl Int

example : (Library.Scalar.int : Ty 0) ≠ Library.Scalar.integer := by decide +kernel

example (q r : Int → Int) : ¬ Fractions.atCall (.hol q r) 1 1 0 0 := by
  rw [Fractions.hol4_iff]; simp

example (t : Rat) : Fractions.atCall .isabelle () t 0 0 := Fractions.isabelle t 0 0

open Datatype.Indexed.Ground.Client
private abbrev inputs : Fin 2 → Types D Emitted.Native.D :=
  fun _ => (pair p s).pair (Equiv.refl Int)

private def ratUse := ((Readback.selected (build p s)).findSome? fun site =>
  (site.type? Fractions.names Emitted.Q Emitted.Q ["rat"]).map Subtype.val).get (by cases p <;> lem_rfl)

private abbrev out : Types D Emitted.Native.D :=
  (ratUse p s).pair (Equiv.refl Rat)

attribute [local irreducible] imported Fractions.use Fractions.rhs pair ratUse

/-- Use the original type substitutions for the two inputs and result.
The numerator and denominator can depend on the caller's binders. -/
private def frac {m} {Γ : Context D Emitted.Native.D m} (t : Rat)
    (xs : ∀ i, Program (Fractions.srcModel p s) (Emitted.Native.model (Fractions.isa p) t) Γ (inputs p s i))
    (h : ∀ ρ, Fractions.atCall p s t
      (run (Fractions.srcModel p s) (xs 0).src (Γ.env ρ)) (run (Fractions.srcModel p s) (xs 1).src (Γ.env ρ))) :
    Program (Fractions.srcModel p s) (Emitted.Native.model (Fractions.isa p) t) Γ (out p s) :=
  (Fractions.use p s).val.program (inputs p s) (out p s) xs h

open Standard.VerifiedTargets.Emitted.Ground (symbolEq)

private def probe := lem_files% ["num.lem" => "
declare isabelle target_rep function rationalFromFrac n d = (`Fract` n d)
declare hol      target_rep function rationalFromFrac n d = (`rat_cons` n d)"]

private def swapped (isa : Bool) : Term Emitted.Native.F Fin.elim0 (Ty.arrows Fractions.nativeIns Emitted.Q) :=
  if isa then .lam (.lam (lem_app% (Emitted.Native.g .fract) [.var 0, .var 1]))
  else .lam (.lam (lem_app% (Emitted.Native.g .cons) [.var 0, .var 1]))

private def inspect (d : Surface.Decl) : Bool :=
  match d.val with
  | .directive (.termRep t .function _ xs (.replacement e)) =>
    let isa := t == .isabelle
    let I := Emitted.Native.table isa
    let check q table (v : Core.Linked Emitted.Native.F 0 0) := (abstracts? q table symbolEq t e.val [] xs (d := 0) v).isSome
    let v := (Fractions.rhs isa).erase
    check Fractions.names I v && !(check Fractions.names I (swapped isa).erase) &&
      !(check {} I v) && !(check Fractions.names {I with instances := I.instances ++ I.instances} v)
  | _ => false

private theorem operands : probe.val.flatMap (fun f => f.decls.map inspect) = [true, true] := by lem_rfl

private theorem extra_fields :
    (Readback.selected (build p s)).all fun site =>
      (site.type? Fractions.names Library.Scalar.int Library.Scalar.integer ["int", "int"]).isNone := by
  cases p <;> lem_rfl

run_elab do
  for name in [``Site.original, ``selected_iff, ``Site.term?, ``Site.type?, ``TermUse.call_iff, ``TermUse.transport_iff,
      ``TermUse.all_iff, ``certify?, ``Import.transfer, ``Maybe.Certificate.remaining, ``Maybe.Certificate.value,
      ``Maybe.Certificate.elim_eq, ``Maybe.Certificate.refutes, ``Fractions.hol4_iff, ``Fractions.isabelle, ``pair, ``frac, ``TermUse.program, ``operands, ``extra_fields] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"

end Silmaril.Logic.Lem.Directives.Readback.Tests
