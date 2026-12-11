module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Template

/-! # The phantom type of the selected Machine_word size printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration Library

/-- The type in this ascription is a *backend* operator. Machine_word
has not yet declared the similarly named source type. -/
structure Size where
  head : String
  witness : String
  fn : Surface.Span
  ann : Surface.Span
  arg : Surface.Span
  ty : Surface.Span
  param : Surface.Span

abbrev Size.index : Ty 1 := Word.itself (.param 0)

def Size.input (r : Size) : Surface.Expr :=
  ⟨r.ann, .typed ⟨r.arg, .backend r.witness⟩ ⟨r.ty, .backend "itself" [⟨r.param, .var "a"⟩]⟩⟩

def Size.rhs (r : Size) : Surface.ExprNode := .app ⟨r.fn, .backend r.head⟩ r.input

def Size.read : (e : Surface.ExprNode) → Option {z : Size // z.rhs = e}
  | .app ⟨f, .backend op⟩ ⟨l, .typed ⟨x, .backend arg⟩ ⟨a, .backend "itself" [⟨b, .var "a"⟩]⟩⟩ =>
    some ⟨⟨op, arg, f, l, x, a, b⟩, rfl⟩
  | _ => none

variable {t : Surface.Target} (r : Size) (p : Standard.Prepared t) (w : World) (ns : Namespace)

def Size.body : Template p w ns ["a"] [] Fin.elim0 r.rhs .nat :=
  ⟨[(r.head, .arr Size.index .nat), (r.witness, Size.index)],
   .app (.form (.token (.head _)) fun i => i.elim0)
     (.form (.itself (i := 0) rfl) fun _ => .form (.token (.tail _ (.head _))) fun i => i.elim0)⟩


/-- Example interpretation in the chosen word profile. A phantom
type is recovered from the argument type, never from a site identifier. -/
def Size.table (P : Word.Profile) (D : TypeModel) : Operations D :=
  letI := D
  fun t text a =>
    match t, text, a with
    | .hol, "dimindex", .arr (.named ⟨["Machine_word"], "itself", 1, 0⟩ _ args) .nat
    | .isabelle, "len_of", .arr (.named ⟨["Machine_word"], "itself", 1, 0⟩ _ args) .nat =>
        some (fun _ => P.width ((args 0).denote Fin.elim0))
    | .hol, "the_value", .named ⟨["Machine_word"], "itself", 1, 0⟩ sizes args
    | .isabelle, "TYPE(_)", .named ⟨["Machine_word"], "itself", 1, 0⟩ sizes args =>
        some ((Ty.named Word.itselfHead sizes args).denote Fin.elim0).point
    | _, _, _ => none

def Size.printed (r : Size) (t : Surface.Target) : Prop :=
  (t = .hol ∧ r.head = "dimindex" ∧ r.witness = "the_value") ∨
  (t = .isabelle ∧ r.head = "len_of" ∧ r.witness = "TYPE(_)")

theorem Size.entries {D : TypeModel} (P : Word.Profile) (τ : Fin 1 → Ty 0) (ok : r.printed t) :
    lookup (Size.table P D) t τ r.head (.arr Size.index .nat) = some (fun _ => P.width (environment D τ 0)) ∧
      (lookup (Size.table P D) t τ r.witness Size.index).isSome := by
  rcases ok with ⟨rfl, op, v⟩ | ⟨rfl, op, v⟩ <;> rw [op, v] <;> exact ⟨rfl, rfl⟩

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
