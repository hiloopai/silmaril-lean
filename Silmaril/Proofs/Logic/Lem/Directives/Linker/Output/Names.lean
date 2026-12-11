module

public import Silmaril.Logic.Lem.Directives.Linker.Output.Defs
public import Silmaril.Logic.Lem.Directives.Process

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Output.Proofs
open Elaboration

theorem update (h : History) (sym : Subject) (op : Admin) (l : Surface.Span)
    (free : sym.kind == .mod → (read h sym).renamed = none) :
    (read h sym).update l sym.kind op = .ok (read ((sym, op) :: h) sym) := by
  have same : (sym == sym) = true := by
    change ((sym.kind == sym.kind) && (sym.key == sym.key)) = true
    have k : (sym.kind == sym.kind) = true := by cases sym.kind <;> rfl
    simp [k]
  have add : forSubject ((sym, op) :: h) sym = op :: forSubject h sym := by simp [forSubject, same]
  have fresh : (sym.kind == .mod && (read h sym).renamed.isSome) = false := by
    cases e : sym.kind == .mod <;> simp_all
  cases op <;> simp only [Presentation.update, fresh, Bool.false_eq_true, ↓reduceIte]
  all_goals simp only [read, add]; rfl

theorem other (h : History) (sym x : Subject) (op : Admin) (different : x ≠ sym) :
    read ((x, op) :: h) sym = read h sym := by
  have ne : (x == sym) = false := by
    obtain ⟨kind, key⟩ := x
    obtain ⟨kind', key'⟩ := sym
    change ((kind == kind') && (key == key')) = false
    cases kind <;> cases kind' <;> first | rfl | (simp; intro _; simpa using different)
  simp [read, forSubject, ne]

theorem modules_append (h : History) (t : Surface.Target) (parent xs ys : Key) :
    modules h t parent (xs ++ ys) = modules h t parent xs ++ modules h t (parent ++ xs) ys := by
  induction xs generalizing parent with
  | nil => simp [modules]
  | cons x xs ih => simp [modules, ih, List.append_assoc]

theorem identifier_value (h : History) (t : Surface.Target) (parent : Key) (x : String) (ascii : Bool) :
    let sym := (⟨.function, parent ++ [x]⟩ : Subject)
    let alt := if ascii then (read h sym).ascii else none
    identifier h t sym ascii =
      some ⟨modules h t [] parent ++ [alt.getD ((read h sym).renamed.getD x)], alt.isSome⟩ := by
  have value : (Surface.Component.function == .mod) = false := rfl
  simp [identifier, value]
  cases ascii <;> cases (read h ⟨.function, parent ++ [x]⟩).ascii <;> simp

end Silmaril.Logic.Lem.Directives.Linker.Output.Proofs
