module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # Source binding forms shared by pattern lowering and the grouping reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Expression

/-- Keep a return annotation inside a local function's binders. A
constructor application instead decomposes the annotated initializer. -/
def localBindingWith (constructor : Surface.Path → Bool) (b : Surface.Binding Surface.Expr) :
    Surface.Pattern × Surface.Expr :=
  let rhs := Elaboration.annotate b.annotation b.body
  match b.head with
  | .value p => (p, rhs)
  | .function name ps =>
    let id : Surface.Path := ⟨name, []⟩
    if constructor id then (⟨name.span, .app id ps⟩, rhs)
    else (⟨name.span, .app id []⟩, Elaboration.curry ps rhs)

/-- A single product pattern enforces linearity across all parameters. -/
def params (p : Surface.Pattern) (ps : List Surface.Pattern) : Surface.Pattern :=
  if ps.isEmpty then p else ⟨p.span, .tuple (p :: ps)⟩

/-- Discover names in scope order. Only unqualified bare names
need disambiguation. An alias always introduces a binder. -/
def namesWith (binder : Surface.Name → Bool) (pat : Surface.Pattern) : List String :=
  match pat with
  | ⟨_, .wild⟩ | ⟨_, .lit _⟩ => []
  | ⟨_, .alias p x⟩ => x.val :: namesWith binder p
  | ⟨_, .typed p _⟩ | ⟨_, .paren p⟩ => namesWith binder p
  | ⟨_, .add x _⟩ => [x.val]
  | ⟨_, .app id []⟩ =>
    if id.rest.isEmpty && binder id.root then [id.root.val] else []
  | ⟨_, .app _ ps⟩ | ⟨_, .tuple ps⟩ | ⟨_, .list ps⟩ | ⟨_, .vector ps⟩ | ⟨_, .vectorConcat ps⟩ =>
    (ps.map (namesWith binder)).reverse.flatten
  | ⟨_, .cons h t⟩ => namesWith binder t ++ namesWith binder h
  | ⟨_, .record fields⟩ => (fields.map fun f => namesWith binder f.2).reverse.flatten
termination_by sizeOf pat
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fields›; cases f; simp_all; omega

end Silmaril.Logic.Lem.Pattern.Expression

namespace Silmaril.Logic.Lem.Pattern.Linker

/-- Look through transparent wrappers only. In particular, do not take a
constraint from under an intervening binder which might shadow a parameter. -/
def matchBody? (rhs : Surface.Expr) : Option (Surface.Expr × List (Surface.Pattern × Surface.Expr)) :=
  match rhs with
  | ⟨_, .paren e⟩ | ⟨_, .block e⟩ | ⟨_, .typed e _⟩ => matchBody? e
  | ⟨_, .cases (some src) rows⟩ => some (src, rows)
  | _ => none
termination_by sizeOf rhs

end Silmaril.Logic.Lem.Pattern.Linker
