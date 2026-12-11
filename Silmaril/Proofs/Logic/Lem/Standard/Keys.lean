module

public import Silmaril.Logic.Lem.Standard.Defs
import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.Library.Numbers.Fields.Defs
public import Silmaril.Logic.Lem.Library.Boolean.Thms

/-! # Separation of the library operations by canonical module and key -/

namespace Silmaril.Logic.Lem.Standard.Proofs
open Elaboration
variable {t : Surface.Target}

public inductive Area where
  | ordinary | basic | word | collections | description
  deriving DecidableEq

@[expose] public def area : Key → Area
  | ["Basic_classes"] => .basic
  | ["Function_extra"] => .description
  | ["Word"] | ["Machine_word"] | ["BitwiseCompatibility"] => .word
  | ["Map"] | ["Map_extra"] | ["Set"] | ["Set_helpers"] | ["Set_extra"] | ["Relation"] => .collections
  | _ => .ordinary

public theorem wordArea (e : Library.Word.Symbol) : area e.owner = .word := by
  cases e <;> rfl

public theorem collectionArea (o : Library.Collections.Op) : area o.slot.key.dropLast = .collections := by
  cases o <;> rfl

public theorem symbolArea (e : Library.Adapter.Symbol) : area e.key.dropLast = .ordinary := by
  cases e with
  | scalar z => cases z <;> rfl
  | boolean o => rfl
  | failwith => rfl

public theorem areaAt {s : Scope} {x k} (key : s.key x = k) : area s.path = area k.dropLast := by
  simp [← key, Scope.key]

public theorem distinctCons {s : Scope} (h : area s.path ≠ .ordinary) (x : String) :
    s.key x ≠ Recursion.Spine.Cons.key := fun eq => h ((areaAt eq).trans rfl)

public theorem separate (e : Library.Adapter.Symbol) : e.key ≠ Recursion.Spine.Cons.key := by
  cases e with
  | scalar z => cases z <;> simp [Library.Adapter.Symbol.key, Library.Scalar.External.key, Recursion.Spine.Cons.key]
  | boolean o => simp [Library.Adapter.Symbol.key, Library.Boolean.Op.key, Recursion.Spine.Cons.key]
  | failwith => decide

@[expose] public def otherKeys := Recursion.Spine.Cons.key :: Library.Adapter.symbols.map Library.Adapter.Symbol.key

public theorem symbolKey (e : Library.Adapter.Symbol) : e.key ∈ otherKeys := by
  apply List.mem_cons_of_mem
  apply List.mem_map_of_mem
  cases e with
  | boolean op => exact List.mem_append_right _ (List.mem_map_of_mem op.mem_ops)
  | failwith => exact List.mem_append_left _ (List.mem_cons_self ..)
  | scalar e =>
    apply List.mem_append_left
    apply List.mem_cons_of_mem
    apply List.mem_map_of_mem
    cases e <;> try decide
    case fromNumeral k => cases k <;> decide
    case arithmetic k o => cases k <;> cases o <;> decide
    case comparison k o => cases k <;> cases o <;> decide

/-- Check the finite naming tables, independent of the allocated carriers. -/
private def apart (p : Library.Numbers.Profile) (z : p.choice Rat) (D : Core.TypeModel) :=
  ((Library.Numbers.Rational.catalogue p z D).operations.map Library.Numbers.Op.key).all fun k => !otherKeys.contains k && area k.dropLast == .ordinary

set_option maxRecDepth 4096 in
private theorem tables (p : Library.Numbers.Profile) (z : p.choice Rat) (D : Core.TypeModel) : apart p z D := by
  have digits : toString (32 : Nat) = "32" ∧ toString (64 : Nat) = "64" := by
    constructor <;> cbv <;> rw [Nat.repr_of_ge (by decide), Nat.repr_of_lt (by decide)]
    all_goals simp only [String.singleton_eq_ofList, ← String.ofList_append]; congr 1; simp
  cases p
  · change apart holNumbers (0 : Rat) .unit = true
    simp only [apart, Library.Numbers.Rational.catalogue, Library.Numbers.catalogue, Library.Numbers.words, Library.Numbers.wordOps, digits.1, digits.2]
    decide +kernel
  · change apart .isabelle () .unit = true
    simp only [apart, Library.Numbers.Rational.catalogue, Library.Numbers.catalogue, Library.Numbers.words, Library.Numbers.wordOps, digits.1, digits.2]
    decide +kernel

public theorem numberKey (a : Prepared t) {k e} (found : a.numbers.lookup k = some e) :
    k ∉ otherKeys ∧ area k.dropLast = .ordinary := by
  have test : (a.numbers.operations.map Library.Numbers.Op.key).all fun k => !otherKeys.contains k && area k.dropLast == .ordinary := by
    have keys {D E : Core.TypeModel} (h : D = E) :
        Library.Numbers.Op.key ∘ numberAt h = Library.Numbers.Op.key := rfl
    simp only [Prepared.numbers, List.map_map, keys, List.map_append, List.all_append, Bool.and_eq_true]
    constructor
    · cases t
      case hol => exact tables holNumbers (0 : Rat) _
      case isabelle => exact tables .isabelle () _
      all_goals rfl
    · cases h : a.reals? with
      | none => rfl
      | some model =>
        simp only [Option.map_some, Option.getD_some, (model a.types).property]
        cases t <;> rfl
  have mem := List.mem_of_find?_eq_some found
  have matchKey := List.find?_some found
  have eq : e.key = k := eq_of_beq matchKey
  have h := List.all_eq_true.mp test e.key (List.mem_map_of_mem mem)
  simpa [eq] using h

end Silmaril.Logic.Lem.Standard.Proofs
