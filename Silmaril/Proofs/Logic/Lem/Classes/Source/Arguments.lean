module

public import Silmaril.Logic.Lem.Classes.Source.Defs

public section
namespace Silmaril.Logic.Lem.Classes.Source.Proofs
open Elaboration (Namespace)
open Surface (Pattern PatternNode)

private theorem read_iff (ns : Namespace) (p : PatternNode) (x : String) :
    argumentName ns p = some x ↔ Argument ns p x := by
  constructor
  · induction p using Directives.formal.induct with
    | case1 y =>
      simp only [argumentName, Directives.formal]
      cases h : ns.constructorAt [y.val] <;> simp [h]
      intro eq
      cases eq
      exact .name _ h
    | case2 _ _ ih => exact fun h => .typed (ih h)
    | case3 _ ih => exact fun h => .paren (ih h)
    | case4 => simp [argumentName, Directives.formal]
  · intro h
    induction h with
    | name y hy => simp [argumentName, Directives.formal, hy]
    | typed _ ih | paren _ ih => exact ih

theorem argumentNames_iff (ns : Namespace) (ps : List Pattern) (xs : List String) :
    argumentNames ns ps = some xs ↔ Arguments ns ps xs := by
  change ps.mapM (fun p => argumentName ns p.val) = some xs ↔ _
  induction ps generalizing xs with
  | nil =>
    cases xs <;> simp [Arguments]
    intro h; cases h
  | cons p ps ih =>
    rw [List.mapM_cons]
    cases xs <;> simp [Option.bind_eq_some_iff, ih, read_iff, Arguments]
    intro h; cases h

theorem validFormals_iff (ns : Namespace) (x : Surface.Name) (ps : List Pattern) :
    validFormals ns (.function x ps) = true ↔ ∃ xs, Arguments ns ps xs ∧ xs.Nodup := by
  simp [validFormals, Option.any_eq_true, argumentNames_iff]

private theorem methods_valid {ns ds es} (h : MethodsIn ns ds es) {b}
    (mem : Surface.ValueDef.plain .all b ∈ ds) : validFormals ns b.head := by
  induction h with
  | nil => cases mem
  | cons ok _ _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq; exact ok
    · exact ih tail

theorem instance_arguments {ns heads lookup flag quant path arg ds a}
    (h : InstanceUsing ns heads lookup (.instanceDef flag quant path arg ds) a)
    {x ps ann rhs} (mem : Surface.ValueDef.plain .all ⟨.function x ps, ann, rhs⟩ ∈ ds) :
    ∃ xs, Arguments ns ps xs ∧ xs.Nodup := by
  cases h with
  | mk _ _ _ _ _ _ methods _ _ _ =>
    exact (validFormals_iff _ _ _).mp (methods_valid methods mem)

end Silmaril.Logic.Lem.Classes.Source.Proofs
