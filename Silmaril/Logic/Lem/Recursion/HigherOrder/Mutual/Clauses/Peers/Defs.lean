module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe.Defs
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Structural
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

/-! # Two polymorphic curried members in one ordered source matrix -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers
open Core
open scoped Shallow
open Probe (start lib site? xs pub)

def source := lem_files% ["demo.lem" =>
"val f : forall 'a. list 'a -> bool -> bool
val g : forall 'a. list 'a -> bool -> bool
let rec f [] b = b
and f (x :: xs) b = g xs b
and g [] b = false
and g (x :: xs) b = f xs b
"]

abbrev ps := ["a"]
abbrev sig : Signature 1 2 := ⟨fun _ => .list (.param 0), fun _ => .arr .bool .bool⟩
def exports := Exports.shared ps sig
def args : Arguments sig := ⟨fun _ => 1, fun _ _ => .bool, fun _ => .bool, fun _ => rfl⟩
def file := source.val[0]'(by decide)
def decl := file.decls[2]'(by decide)
def bindings := match decl.val with
  | .value (.recursive _ bs) => bs
  | _ => []

theorem shape : decl.val = .value (.recursive .all bindings) := by lem_rfl

variable (isa : Bool)
def layout := Shallow.success
  (Elaboration.layoutWith (Source.hooks (Probe.target isa) .unit).plan (Probe.target isa)
    (Elaboration.origin file) 32
    (Elaboration.fileScope [] (start isa) file "Demo") file.decls)
  (by cases isa <;> lem_rfl)

def scope := (site? (layout isa).val.val.2).get (by cases isa <;> lem_rfl)
def jobs := [Elaboration.Job.install (scope isa) decl pub]
theorem issued : (layout isa).val.val.2 = jobs isa := by cases isa <;> lem_rfl

def heads (j : Fin bindings.length) : Head (bindings.get j) :=
  (head? _).get (by revert j; decide +kernel)

def header : Header (start isa) (scope isa) bindings ps xs sig exports where
  nonempty := by decide
  params := by decide
  names := by lem_rfl
  spec := by intro i; apply Spine.Specification.signed <;> revert i <;> cases isa <;> decide +kernel
  slot := by cases isa <;> decide +kernel
  fresh := fun _ => ⟨rfl, rfl⟩
  args := args
  head := heads
  arity := by decide +kernel

def matrix? := ordinary? (header isa) ((lib isa).resolver (scope isa).visible ps)
  rfl rfl (Elaboration.synth (start isa) (scope isa).visible ps 16) 8

theorem reads : (matrix? isa).isSome := by cases isa <;> lem_rfl

def origin : Origin .standard (start isa) (scope isa) bindings ps xs sig exports where
  header := header isa
  plain := by simp only [xs, List.forall_mem_cons]; cases isa <;> exact ⟨by lem_rfl, by lem_rfl, by simp⟩
  lib := lib isa
  view := ()
  forms := Reconstruction.Expression.ordinary ps
  matrix := (matrix? isa).get (reads isa)

/-- The original four equations, independently of either compiler. -/
def Rows {A : Type} (f g : List A → Bool → Bool) : Prop :=
  (∀ b, f [] b = b) ∧
  (∀ x tl b, f (x :: tl) b = g tl b) ∧
  (∀ b, g [] b = false) ∧
  (∀ x tl b, g (x :: tl) b = f tl b)

/-- In the cons arm, index zero is the tail. Each call returns
the peer's entire function of the second formal. -/
def demand (F : Fragment) : Group F sig where
  rules := Fin.cases (.list (.ret (.lam (.var 0))) (.tail 1 (.var 0)))
    (fun _ => .list (.ret (.lam (.bool false))) (.tail 0 (.var 0)))

theorem checked (F : Fragment) : (demand F).structural = true := rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers
