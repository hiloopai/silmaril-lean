module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Defs
public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Schedule.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Chain.Proofs

open Core Source
open Elaboration (World Scope Publication)
variable {D : TypeModel} {Q : Adapter.Full D} {t : Surface.Target} {w : World}
  {s u : Scope} {d e : Surface.Decl} {p q : Publication} (c : Chain Q t w s d p u e q)

theorem runtime :
    letI := w.types
    c.world.runtime.reduct c.second.hom =
      Compile.extend mul (Compile.extend add (w.runtime.reduct c.constructors)) :=
  (c.second.runtime Q c.plainMul).trans
    (congrArg (@Compile.extend w.types _ _ _ _ mul) (c.first.runtime Q c.plainAdd))

theorem add_result (a b : Nat) (z : Peano.Carrier w.types) :
    c.value c.addSymbol (c.numeral a) (c.numeral b) z = true ↔ c.numeral (a+b) = z := by
  let _ := w.types
  have h := congrFun (congrFun (congrFun (runtime c) ternaryScheme) (.inl (.inr (.rel 0)))) Fin.elim0
  change c.value c.addSymbol = _ at h
  rw [h]
  exact (Compile.eval_declaration (w.runtime.reduct c.constructors) Fin.elim0 add 0
    (triple (c.numeral a) (c.numeral b) z)).trans
    (add_numerals (w.runtime.reduct c.constructors) a b z)

theorem mul_result (a b : Nat) (z : Peano.Carrier w.types) :
    c.value c.mulSymbol (c.numeral a) (c.numeral b) z = true ↔ c.numeral (a*b) = z := by
  let _ := w.types
  have h := congrFun (congrFun (congrFun (runtime c) ternaryScheme) (.inr (.rel 0))) Fin.elim0
  change c.value c.mulSymbol = _ at h
  rw [h]
  exact (Compile.eval_declaration (Compile.extend add (w.runtime.reduct c.constructors)) Fin.elim0 mul 0
    (triple (c.numeral a) (c.numeral b) z)).trans
    (mul_numerals (w.runtime.reduct c.constructors) a b z)

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Chain.Proofs
