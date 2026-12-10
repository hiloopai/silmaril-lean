module

public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch
public import Silmaril.Logic.Lem.Classes.Link.Thms

/-! # Lower an overload without exposing dictionary arguments in Lem syntax -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core Indreln.Binders
open Elaboration (World Key Namespace Check reject)

def usesOverload {F : Fragment} : {d : Nat} → Inference.Expr (source F) d → Bool
  | _, .global u => Link.tagged ⟨_, u⟩
  | _, .app f x => usesOverload f || usesOverload x
  | _, .lam e => usesOverload e
  | _, _ => false

def keep {n d : Nat} (Γ : Ctx n d) : Ren Γ Γ := fun i => ⟨i, rfl⟩

/-- A dictionary local identifies the class and parameter even when
two interfaces have identical Core carriers. This prefix is outside
the source identifier grammar. -/
def dictionaryName {n : Nat} (p : Requirement n) : String :=
  "#dictionary:" ++ reprStr p.cls.path ++ ":" ++ toString p.param.val

def dictionaries {n : Nat} (ls : List String) (Γ : Ctx n ls.length) : Bindings Γ := fun p => do
  let i ← ls.finIdxOf? (dictionaryName p)
  if h : Γ i = p.goal.dict then some ⟨i, h⟩ else none

def Expression (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) (a : Ty ps.length) (out : Term w.frag Γ a) : Prop :=
  ∃ (rs : List (Entry w.frag)) (t : Term (source w.frag) Γ a),
    Installed w ctx.factories rs ∧
    Elaboration.Resolved (Link.view w (ctx.names w)) ns ls e (Inference.forget t.erase) ∧
    Translates w.data rs (keep Γ) (dictionaries ls Γ) t out

variable (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.Expr)

abbrev Checked := Σ a, {out : Term w.frag Γ a // Expression w ctx ns ps ls Γ e.val a out}

/-- The common resolver fixes canonical names. Use the ordinary expected
type before inserting dictionaries, including under local binders. -/
def checkExpr (depth : Nat)
    (u : {u // Elaboration.Resolved (Link.view w (ctx.names w)) ns ls e.val u})
    (hint : Option (Ty ps.length)) : Check (Checked w ctx ns ps ls Γ e) := do
  let some ⟨rs, hr⟩ := load w ctx.factories | reject e.span "invalid class instance table"
  let a ← match hint with
    | some a => pure a
    | none => do
      let some p := Inference.infer Γ u.val | reject e.span "inconsistent overloaded application"
      unless p.residuals.isEmpty do reject e.span "ambiguous overloaded application"
      pure (Inference.Pattern.decode Ty.param (fun _ => .bool) p.type)
  match h : Inference.check Γ u.val a with
  | none => reject e.span "ambiguous or ill-typed overloaded expression"
  | some t =>
    let B : Backend w.frag := ⟨w.data, rs, depth⟩
    match ht : B.translate (keep Γ) (dictionaries ls Γ) t with
    | none => reject e.span "missing dictionary or exhausted class search"
    | some result =>
      have he := ((Inference.check_eq_some_iff t).mp h).1
      return ⟨a, result, rs, t, hr, he.symm ▸ u.property, B.translate_sound ht⟩

/-- Pass through mixed arguments checked by other adapters. The ordinary
application rule combines the resulting child proof with the overload. -/
def expressionWith {policy : Elaboration.Rules} (hr : w.rules = some policy)
    (accept : ∀ (e : Surface.ExprNode) a t, Expression w ctx ns ps ls Γ e a t →
      policy.expression w.frame ns ps ls Γ e a t)
    (go : Elaboration.Recur w ns ps) (fuel : Nat) (hint : Option (Ty ps.length)) :
    Option (Check (Elaboration.Synth w ns ps ls Γ e.val)) :=
  let lookup := Elaboration.resolveExpr (Link.view w (ctx.names w)) ns fuel ls
  match lookup e with
  | some u =>
    if usesOverload u.val then some (do
      let ⟨a, t, ht⟩ ← checkExpr w ctx ns ps ls Γ e fuel u hint
      return ⟨a, Elaboration.Checked.adapt t hr (accept _ _ _ ht)⟩)
    else none
  | none =>
    match e with
    | ⟨span, .ident p⟩ =>
      if overloaded ns (Elaboration.components p) then
        some (reject span "overloaded symbol is unavailable")
      else none
    | ⟨span, .app f x⟩ => do
      let u ← lookup f
      guard (usesOverload u.val)
      return do
        let ⟨a, arg, ha⟩ ← go ls Γ x none
        let some b := Elaboration.appliedType Γ u.val a hint
          | reject span "cannot determine overloaded head type"
        let ⟨ty, fn, hf⟩ ← checkExpr w ctx ns ps ls Γ f fuel u (some (.arr a b))
        if eq : ty = .arr a b then
          let head := eq ▸ Elaboration.Checked.adapt fn hr (accept _ _ _ hf)
          return ⟨b, .app head.term arg, .app head.lowers ha⟩
        else reject span "unexpected overloaded head type"
    | _ => none

end Silmaril.Logic.Lem.Classes.Adapter
