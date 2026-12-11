module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Body
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Defs

/-! # Original operands of dictionary-prefixed instance methods -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction Lem.Reconstruction.Expression
open Elaboration (World Namespace bindingRhs)

abbrev Binding := Surface.Binding Surface.Expr

/-- Identify the two telescope lengths without reordering any binders.
The result accounts for the entire normalized RHS and exact field term. -/
inductive Method (w : World) (ns : Namespace) (ps ls : List String) {X : Forms ps}
    (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag) (b : Binding) :
    {n d : Nat} → {Γ : Ctx n d} → {a : Ty n} → Term w.frag Γ a → Type 1 where
  | mk {Γ a x rhs} {t : Term w.frag Γ a} : bindingRhs b = some (x, rhs) → Binding.Exposes X →
      Read.Result w ns code ok ls Γ rhs.val t → Method w ns ps ls code ok b t

variable {w : World} {ns : Namespace} {ps ls : List String} {X : Forms ps}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag} {b : Binding}
    {n d : Nat} {Γ : Ctx n d} {a : Ty n}

abbrev Operand (w : World) (ns : Namespace) (ps : List String) (X : Forms ps) (e : Surface.Expr) :=
  Binding.Body w.lookup ns X e.val

def Operand.context {e} (u : Operand w ns ps X e) : Whole.Context :=
  ⟨ps, u.locals, u.ctx, u.type, X⟩

def Method.operand {u : Term w.frag Γ a} : Method w ns ps ls code ok b u → Operand w ns ps X b.body
  | .mk h expose v => (Binding.focus expose b h v.tree).body

theorem Method.meets {u : Term w.frag Γ a} (m : Method w ns ps ls code ok b u) :
    m.operand.tree.Meets code ok := by
  cases m with | mk h expose v => exact (Binding.focus expose b h v.tree).under.meets v.meets

def method? (go : Read.Reader w ns code ok) (expose : Binding.Exposes X) (ls : List String) (b : Binding)
    (u : Term w.frag Γ a) : Option (Method w ns ps ls code ok b u) :=
  if h : n = ps.length ∧ d = ls.length then
    match n, d, h.1, h.2, Γ, a, u with
    | _, _, rfl, rfl, Γ, _, t =>
      match eq : bindingRhs b with
      | some (_, rhs) => (go ls Γ rhs.val t).map (Method.mk eq expose)
      | none => none
  else none

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
