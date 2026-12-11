module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Batch

/-! # A uniform certificate for unary rules with a Boolean literal premise -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized.Unary
open Core Reconstruction.Expression
open Elaboration (World Namespace)

/-- Preserve the original names and spans, including the two distinct
occurrences of the argument. -/
structure Row (m : Surface.Relation) where
  label : Surface.Name
  binder : Surface.Name
  guardSpan : Surface.Span
  test : Bool
  target : Surface.Name
  argSpan : Surface.Span
  arg : Surface.Name
  resolves : target.val = m.name.val
  reads : arg.val = binder.val
  distinct : binder.val ≠ m.name.val

variable {m : Surface.Relation} {ns : Namespace}

def Row.source (r : Row m) : Surface.Rule :=
  ⟨r.label, [(r.binder, none)], ⟨r.guardSpan, .lit (.bool r.test)⟩, r.target,
    [⟨r.argSpan, .ident ⟨r.arg, []⟩⟩]⟩

structure Domain (ns : Namespace) (m : Surface.Relation) where
  params : Numeric.Source.Params
  numeric : params.sizes ≠ []
  ranges : List (Numeric.Constraint params.sizes.length)
  arg : params.Ty
  typed : Numeric.Source.SpecifiesIn ns m.scheme ⟨params, ranges, .arr arg .bool⟩
  plain : generates [m] = false
  populated : ∃ ν, Numeric.Satisfies ranges ν

def Domain.header (u : Domain ns m) : Headers ns [m] where
  params := u.params
  numeric := u.numeric
  ranges := u.ranges
  args _ := [u.arg]
  typed i := by cases Fin.eq_zero i; exact u.typed
  predicates := u.plain

variable (w : World) (u : Domain ns m) (r : Row m) (v : u.header.Index)

def rule : Positive.RuleTree w ns u.params.types [m] (u.header.sig v) (u.header.annotation v)
    (Reconstruction.Expression.ordinary u.params.types) r.source where
  locals _ := u.arg.erase v.val
  distinct := by simpa [Positive.names, localNames, Row.source] using r.distinct
  annotations i _ h := by cases Fin.eq_zero i; cases h
  member := ⟨0, by simp⟩
  target := r.resolves
  arity := rfl
  premise := .bool
  args j := by
    cases Fin.eq_zero j
    exact .var (ls := [r.binder.val, m.name.val]) (p := ⟨r.arg, []⟩) (i := (0 : Fin 2)) rfl
      (by simp [r.reads, List.finIdxOf?_cons])

def group : Positive.Group w ns u.params.types [m] [r.source] (u.header.sig v) (u.header.annotation v)
    (Reconstruction.Expression.ordinary u.params.types) noForms where
  nonempty := by simp
  members := by simp
  labels := by simp
  rule k := by cases Fin.eq_zero k; exact rule w u r v
  covers i := by cases Fin.eq_zero i; exact ⟨(0 : Fin 1), rfl⟩

def family (D : TypeModel) : Family (Sized.ordinary D) w ns [m] [r.source] where
  header := u.header
  populated := let ⟨ν, ok⟩ := u.populated; ⟨⟨ν, ok⟩⟩
  code _ := noForms
  ok _ := fun _ _ => True
  group := group w u r
  meets v k := by cases Fin.eq_zero k; exact ⟨trivial, fun j => by cases Fin.eq_zero j; trivial⟩

end Silmaril.Logic.Lem.Indreln.Source.Sized.Unary
