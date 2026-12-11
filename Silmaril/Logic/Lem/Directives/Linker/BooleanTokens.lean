module

public import Silmaril.Logic.Lem.Directives.Linker.Defs
public import Silmaril.Logic.Lem.Sugar.Operators.Thms

/-! # Supplied interpretations of the HOL and Isabelle tokens in Bool.lem

The policy fixes exact spellings and logical meanings. It does not consult
the source subject or a backend printer. The declaration checker separately
proves equality to the original definition.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.BooleanTokens
open Core Elaboration

def negation : Surface.Target → Option String
  | .hol => some "~"
  | .isabelle => some "\\<not>"
  | _ => none

def connective : Surface.Target → String → Option Sugar.Connective
  | .hol, "/\\" | .isabelle, "\\<and>" => some .conj
  | .hol, "\\/" | .isabelle, "\\<or>" => some .disj
  | .hol, "==>" | .isabelle, "\\<longrightarrow>" => some .imp
  | .hol, "<=>" | .isabelle, "\\<longleftrightarrow>" => some .equiv
  | _, _ => none

/-- An interpretation must satisfy the corresponding logical law on every
input, independently of the surrounding binders and type parameters. -/
inductive Meaning (t : Surface.Target) (w : Frame) {n d : Nat} (Γ : Ctx n d) :
    Surface.ExprNode → (a : Ty n) → Term w.frag Γ a → Prop where
  | neg {text} (b : Term w.frag Γ (.arr .bool .bool)) : negation t = some text →
      (letI := w.types
       ∀ δ ρ (x : Bool), b.eval w.runtime δ ρ x = true ↔ ¬ x = true) →
      Meaning t w Γ (.backend text) _ b
  | binary {text op} (b : Term w.frag Γ (.arr .bool (.arr .bool .bool))) :
      connective t text = some op →
      (letI := w.types
       ∀ δ ρ (x y : Bool), b.eval w.runtime δ ρ x y = true ↔ op.holds (x = true) (y = true)) →
      Meaning t w Γ (.backend text) _ b

def rules (t : Surface.Target) : Rules where
  target := t
  expression w _ _ _ Γ := Meaning t w Γ

theorem accounts (t : Surface.Target) (node : Surface.DeclNode) : Accounts t (rules t) node :=
  ⟨fun h => False.elim h, fun h => False.elim h⟩

/-- Emit the existing Boolean combinators using only the original Data
operations, with their certified interpretation in the enclosing world. -/
def adapter (t : Surface.Target) (D : TypeModel) : Adapter (rules t) D := fun _ inc => {
  expression w hr _ ns ps _ ls Γ
    | ⟨_, .backend text⟩, _ =>
      letI := w.types
      let lib : Sugar.Library w.runtime := ⟨w.dataIncludes hr rfl, w.listsIncludes hr rfl⟩
      let checked {a : Ty ps.length} (b : Term w.frag Γ a)
          (h : Meaning t w.frame Γ (.backend text) a b) : Check (Synth w ns ps ls Γ (.backend text)) :=
        .ok ⟨a, Checked.adapt b hr (inc.rules.2.1 _ _ _ _ _ _ _ _ h)⟩
      if h : negation t = some text then
        some (checked (.lam (lib.neg (.var 0))) (.neg _ h
          (fun δ ρ x => Sugar.eval_neg lib δ (ρ.push (a := .bool) x) (.var 0))))
      else match h : connective t text with
      | some op => some (checked (lib.binary op) (.binary _ h (fun δ ρ => Sugar.eval_binary lib δ ρ op)))
      | none => none
    | _, _ => none }

end Silmaril.Logic.Lem.Directives.Linker.BooleanTokens
