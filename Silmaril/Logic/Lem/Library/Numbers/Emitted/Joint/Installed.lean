module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Equations

/-! # Check the two ordinary real-valued compositions at their source names -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Core Reals Standard.VerifiedTargets
variable {t ss} (d : Standard.Linked t ss)
open Indreln.Binders (global)

def fractionBody (i : Binding d .integer) (div : Binding d .div) : Source.Expr d (Z.arr (Z.arr R)) :=
  .lam (.lam (.app (.app (global div.sym) (.app (global i.sym) (.var 1))) (.app (global i.sym) (.var 0))))

def rootBody (i : Binding d .integer) (root : Binding d .sqrt) (floor : Binding d .floor) : Source.Expr d (Z.arr Z) :=
  .lam (.app (global floor.sym) (.app (global root.sym) (.app (global i.sym) (.var 0))))

def matches? {a} (u body : Source.Expr d a) :=
  Directives.Linker.compareBodiesWith (s := ⟨0,a⟩) d.development.world.symbolEq
    (unfoldTerm d.development.files.extension Reals.retain u) body

structure Ordinary {a} (label : String) (body : Source.Expr d a) where
  sym : d.development.world.frag.Const ⟨0,a⟩
  found : d.development.world.lookup ["Num",label] = some ⟨_,sym⟩
  checked : (matches? d (global sym) body).isSome

def ordinary? {a} (label : String) (body : Source.Expr d a) : Option (Ordinary d label body) := do
  let v ← Shallow.value? d.development ["Num",label] ⟨0,a⟩
  if h : v.key = ["Num",label] ∧ (matches? d (global v.symbol) body).isSome then
    return ⟨v.symbol,(congrArg _ h.1.symm).trans v.found,h.2⟩
  else none

structure Compositions where
  int : Binding d .integer
  div : Binding d .div
  sqrt : Binding d .sqrt
  floor : Binding d .floor
  frac : Ordinary d "realFromFrac" (fractionBody d int div)
  root : Ordinary d "integerSqrt" (rootBody d int sqrt floor)

def compositions? : Option (Compositions d) := do
  let i ← binding? d .integer
  let div ← binding? d .div
  let sqrt ← binding? d .sqrt
  let floor ← binding? d .floor
  return ⟨i,div,sqrt,floor,← ordinary? d _ (fractionBody d i div),← ordinary? d _ (rootBody d i sqrt floor)⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
