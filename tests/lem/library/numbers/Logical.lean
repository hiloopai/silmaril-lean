module

public import Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.Library.Numbers.Fields.Defs

/-! # Interpreter-only supplies for checking mathematical Lem developments -/

namespace Silmaril.Logic.Lem.Tests.Numbers
open Core Library Library.Numbers Standard

/-- Num_extra supplies a primitive only on HOL4 for these four source specifications. -/
public def extraPrimitives := ["naturalOfString", "integerDiv_t", "integerRem_t", "integerRem_f"]

private abbrev M (D : TypeModel) := Rational.types (realBase D)

-- No external symbol of this name is provided. Only partial applications
-- with a checked domain and result go into the table.
@[extern "lem_test_no_real_evaluator"]
private def atIndex (t : Surface.Target) (D : TypeModel) (n : Nat)
    (a b : Ty 0) (ok : n < (realOperations t D).length)
    (eq : (realOperations t D)[n].ty = .arr a b)
    (x : @Val _ (M D) Fin.elim0 a) : @Val _ (M D) Fin.elim0 b :=
  let e := (realOperations t D)[n]
  (cast (congrArg (@Val _ (M D) Fin.elim0) eq) e.value) x

private structure Entry where
  name : String
  arg : Ty 0
  result : Ty 0

private def layout : List Entry :=
  let R := Fields.ty
  [⟨"FromNumeral", Scalar.numeral, R⟩, ⟨"FromInteger", Scalar.integer, R⟩,
   ⟨"Div", R, .arr R R⟩, ⟨"Sqrt", R, R⟩,
   ⟨"Floor", R, Scalar.integer⟩, ⟨"Ceiling", R, Scalar.integer⟩] ++
  [Scalar.Arithmetic.add, .minus, .mult].map (fun o => ⟨o.suffix, R, .arr R R⟩) ++
  [Scalar.Comparison.lt, .le, .gt, .ge].map (fun o => ⟨o.suffix, R, .arr R .bool⟩)

private def ops (t : Surface.Target) (on : t = .hol ∨ t = .isabelle) (D : TypeModel) : List (Op (M D)) :=
  have shapes : (realOperations t D).map Op.ty = layout.map (fun e => .arr e.arg e.result) := by
    rcases on with rfl | rfl <;> rfl
  List.ofFn fun (i : Fin layout.length) =>
    let e := layout[i.val]
    have hn : i.val < (realOperations t D).length := by
      have := congrArg List.length shapes
      simp only [List.length_map] at this
      exact this.symm ▸ i.isLt
    have h : (realOperations t D)[i.val].ty = .arr e.arg e.result := by
      simpa [List.getElem?_eq_getElem hn] using congrArg (fun l : List (Ty 0) => l[i.val]?) shapes
    ⟨"Num", "real" ++ e.name, .arr e.arg e.result, atIndex t D i e.arg e.result hn h⟩

/-- The kernel checks the complete list, including names, observations and
the functions supplied by the mathematical catalogue. -/
public def reals : (t : Surface.Target) → Standard.RealModel t
  | .hol => fun D => ⟨ops .hol (.inl rfl) D, rfl⟩
  | .isabelle => fun D => ⟨ops .isabelle (.inr rfl) D, rfl⟩
  | .ocaml | .coq | .tex | .html | .lem => fun _ => ⟨[], rfl⟩

public theorem reals_eq (t : Surface.Target) : reals t = Standard.fullReals t :=
  Standard.RealModel.eq_full _

open Classical in
@[extern "lem_test_no_predicate_evaluator"]
private def universal {α : Type} (f : α → Bool) : Bool := decide (∀ x, f x = true)

private def quantifier (D : TypeModel) : @Model D ⟨Indreln.Compile.Quantifier⟩
  | _, .all, _ => universal

public def predicates (D : TypeModel) : Predicates D :=
  ⟨quantifier D, by funext _ op; cases op; rfl⟩

public theorem predicates_eq : predicates = Standard.fullPredicates :=
  funext fun D => Standard.Predicates.eq_full (predicates D)

end Silmaril.Logic.Lem.Tests.Numbers
