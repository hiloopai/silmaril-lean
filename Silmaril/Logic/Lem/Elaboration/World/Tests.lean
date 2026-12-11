module

import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Logic.Lem.Directives.Linker.Agreement
meta import Lean.Util.CollectAxioms

/-! # Comparing globals without any assumptions about their meanings -/

namespace Silmaril.Logic.Lem.Elaboration
open Core
open Directives.Linker (compareBodiesWith)

private def rules : Rules := {
  target := .hol
  basis D := (Basis.onWith (@Lists.model D) Lists.symbolEq D).sum (Basis.on (@Lists.model D) D) }

private def start := World.start rules .unit
private def bit : Scheme := ⟨0, .bool⟩
private def w := (start.extend ["x"] bit (.bool true)).extend ["y"] bit (.bool true)

-- Distinct definitions of the same Boolean never compare equal.
example : (w.symbolEq bit (.inr .fresh) (.inr .fresh)).isSome := by decide +kernel
example : (w.symbolEq bit (.inl (.inr .fresh)) (.inr .fresh)).isNone := by decide +kernel

-- The initial fragment, a known basis and an opaque basis contain
-- three copies of the very same list constructor and interpretation.
private def consSig : Scheme := ⟨1, .arr (.param 0) (.arr (.list (.param 0)) (.list (.param 0)))⟩
private def intrinsic : w.frag.Const consSig := w.lists _ .cons
private def known : w.frag.Const consSig := .inl (.inl (.inr (.inl ⟨.cons, rfl⟩)))
private def opaqueCons : w.frag.Const consSig := .inl (.inl (.inr (.inr ⟨.cons, rfl⟩)))

example : (w.symbolEq consSig intrinsic intrinsic).isSome := by decide +kernel
example : (w.symbolEq consSig known known).isSome := by decide +kernel
example : (w.symbolEq consSig known intrinsic).isNone := by decide +kernel
example : (w.symbolEq consSig opaqueCons opaqueCons).isNone := by decide +kernel

private def cons (c : w.frag.Const consSig) : Body w.frag consSig :=
  .global ⟨consSig, c, .param⟩

example : (compareBodiesWith w.symbolEq (cons intrinsic) (cons intrinsic)).isSome := by decide +kernel
example : (compareBodiesWith w.symbolEq (cons intrinsic) (cons known)).isNone := by decide +kernel
example : (compareBodiesWith w.symbolEq (cons opaqueCons) (cons opaqueCons)).isNone := by decide +kernel

private def number (n : Nat) : Body w.frag ⟨0, .nat⟩ := (Data.numeral n).map w.data

example : (compareBodiesWith w.symbolEq (number 0) (number 1)).isNone := by decide +kernel
example : (compareBodiesWith w.symbolEq (number 42) (.app (.lam (.var 0)) (number 42))).isSome := by decide +kernel

run_elab do
  for n in [``Fragment.SymbolEq.ofDecidable_iff, ``Extension.symbolEq, ``Basis.onWith_symbolEq,
      ``World.initial_symbolEq, ``World.intrinsic_symbolEq, ``World.start_symbolEq, ``World.install_symbolEq, ``World.fresh_symbolEq] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on unapproved axiom {a}"

end Silmaril.Logic.Lem.Elaboration
