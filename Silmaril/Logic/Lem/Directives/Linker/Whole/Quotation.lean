module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Read

/-! # Typed quotation and inline forms for directive operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole
open Core Elaboration Reconstruction.Expression

variable {n m : Nat} (w : World) (t : Surface.Target) (Γ : Ctx n m) (text : String)

/-- A quotation has no source children. Its code must be one of the
pure combinators or a Boolean operation of the designated library. -/
inductive Quote : Ty n → Type where
  | combinator {a} (u : Term w.frag Γ a) (h : Examples.Combinator t (.backend text) a u) : Quote a
  | neg (L : @Sugar.Library w.types _ w.runtime) (h : BooleanTokens.negation t = some text) :
      Quote (.arr .bool .bool)
  | binary (L : @Sugar.Library w.types _ w.runtime) (op : Sugar.Connective)
      (h : BooleanTokens.connective t text = some op) : Quote (.arr .bool (.arr .bool .bool))

namespace Quote
variable {w t Γ text} {a : Ty n}

def term : Quote w t Γ text a → Term w.frag Γ a
  | .combinator u _ => u
  | .neg L _ => .lam (L.neg (.var 0))
  | .binary L op _ => L.binary op

/-- The four combinators use no primitives. The Boolean operations
are specified by their truth conditions. -/
noncomputable def value (M : @Model w.types w.frag) (δ : TyEnv n) :
    Quote w t Γ text a → @Env _ _ w.types δ Γ → @Val _ w.types δ a
  | .combinator b _, ρ => letI := w.types; b.eval M δ ρ
  | .neg .., _ => fun x => !x
  | .binary _ op _, _ => fun x y => @decide (op.holds (x = true) (y = true)) (Classical.propDecidable _)

theorem interpreted (q : Quote w t Γ text a) : Interpreted t w (.backend text) q.term :=
  letI := w.types
  match q with
  | .combinator _ h => .inl h
  | .neg L h => .inr (.neg _ h (fun δ ρ x => Sugar.eval_neg L δ (ρ.push (a := .bool) x) (.var 0)))
  | .binary L op h => .inr (.binary _ h (fun δ ρ => Sugar.eval_binary L δ ρ op))

def candidate (w : World) (t : Surface.Target) (Γ : Ctx n m) (text : String) (hint : Ty n) :
    Option (Σ a, Quote w t Γ text a) := do
  if let some ⟨a, term, h⟩ := Examples.combinator? (F := w.frag) (Γ := Γ) t text hint then
    return ⟨a, .combinator term h⟩
  match hr : w.rules with
  | none => none
  | some _ =>
    let L : @Sugar.Library w.types _ w.runtime := ⟨w.dataIncludes hr rfl, w.listsIncludes hr rfl⟩
    if h : BooleanTokens.negation t = some text then some ⟨_, .neg L h⟩
    else match h : BooleanTokens.connective t text with
      | some op => some ⟨_, .binary L op h⟩
      | none => none

def check (t : Surface.Target) (text : String) (u : Term w.frag Γ a) :
    Option {q : Quote w t Γ text a // q.term = u} := do
  let ⟨b, q⟩ ← candidate w t Γ text a
  if h : b = a then
    let tag := h ▸ q
    let ⟨eq⟩ ← Read.same? w tag.term u
    return ⟨tag, eq⟩
  else none

inductive Form (w : World) (t : Surface.Target) (ps : List String) : Forms ps where
  | literal {ls Γ text a} (q : Quote w t Γ text a) : Form w t ps ⟨ls, Γ, .backend text, a⟩ Fin.elim0

variable {ps : List String}

def code : Handler (Form w t ps) (Site.Code w.frag)
  | _, _, _, .literal q, _ => q.term

def ready : Condition (Form w t ps) w.frag := fun _ _ => True

noncomputable def meaning (M : @Model w.types w.frag) (δ : TyEnv ps.length) :
    Handler (Form w t ps) (@Site.Value ps w.types δ)
  | _, _, _, .literal q, _ => q.value M δ

def proposer (w : World) (t : Surface.Target) : Read.Proposer w (X := Form w t ps) code ready
  | ⟨_, _, .backend text, _⟩, u => do
    let some ⟨q, h⟩ := check t text u | none
    return ⟨0, Fin.elim0, .literal q, fun i => i.elim0, h, trivial⟩
  | _, _ => none

end Quote
end Silmaril.Logic.Lem.Directives.Linker.Whole
