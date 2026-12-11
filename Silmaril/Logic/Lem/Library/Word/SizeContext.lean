module

public import Silmaril.Logic.Lem.Library.Word.Source

/-! # Resolving the phantom parameter of Machine_word.size -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word
open Core Elaboration

/-- The source terms in the release are a single identifier, optionally
under a lambda. Only the type argument is absent from the resolved term. -/
def sizeReference {F : Fragment} {n d} (i : Fin n) (Γ : Ctx n d) :
    (a : Ty n) → (u : Inference.Expr F d) → Option {t : Term F Γ a // Inference.forget t.erase = u}
  | .nat, @Inference.Expr.global _ _ ⟨1, .nat⟩ c =>
    some ⟨.global ⟨⟨1, .nat⟩, c, fun _ => .param i⟩, rfl⟩
  | .arr _ .nat, .lam (@Inference.Expr.global _ _ ⟨1, .nat⟩ c) =>
    some ⟨.lam (.global ⟨⟨1, .nat⟩, c, fun _ => .param i⟩), rfl⟩
  | _, _ => none

/-- Only use a single rigid parameter with its local Size dictionary.
Resolve the original syntax and insert the dictionary through the same
class translation used by ordinary applications. -/
def sizeExpression (w : World) (ctx : Classes.Adapter.Context) (ns : Namespace)
    (ps ls : List String) (Γ : Ctx ps.length ls.length) (e : Surface.Expr)
    (hint : Option (Ty ps.length)) : Option (Classes.Adapter.Checked w ctx ns ps ls Γ e) := do
  let a ← hint
  guard (ps.length == 1)
  let i ← (List.finRange ps.length).head?
  let dicts := Classes.Adapter.dictionaries ls Γ
  guard (dicts ⟨sizeClass, i⟩).isSome
  let .ident path := (match e.val with | .lambda [_] body => body.val | node => node) | none
  let key ← (ns.resolve path.root.span (components path)).toOption
  guard (key.val == Symbol.nativeSize.key || key.val == ["Machine_word", "size"])
  let u ← resolveExpr (Classes.Link.view w (ctx.names w)) ns 2 ls e
  let t ← sizeReference i Γ a u.val
  let ⟨clear⟩ ← (Classes.Adapter.requireClear e.span (Classes.Adapter.clearUses t.val)).toOption
  let ⟨rs, hr⟩ ← Classes.Adapter.load w ctx.factories
  let backend : Classes.Backend w.frag := ⟨w.data, rs, 1⟩
  match h : backend.translate (Classes.Adapter.keep Γ) dicts t.val with
  | none => none
  | some out =>
    some ⟨a, out, rs, t.val, hr, t.property.symm ▸ u.property, clear, backend.translate_sound h⟩

end Silmaril.Logic.Lem.Library.Word
