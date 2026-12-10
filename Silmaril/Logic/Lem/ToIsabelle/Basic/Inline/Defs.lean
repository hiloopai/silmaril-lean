module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Slots
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # Inlining an instance of structural equality in an open Lem term -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Inline

open Core
open Directives.Linker (sameRef)
open Library.Basic (Op)

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Redirect confirmed occurrences to a local, shifting the local under each binder.
An inconclusive symbol comparison leaves the occurrence intact. -/
def redirect (eq : F.SymbolEq) (r : Ref F n) {d : Nat} {Γ : Ctx n d} {a : Ty n}
    (i : Fin d) (h : Γ i = r.type) : Term F Γ a → Term F Γ a
  | .global s =>
    match sameRef eq r s with
    | some e => (h.trans (congrArg Ref.type e.down)) ▸ .var i
    | none => .global s
  | .var j => .var j
  | .bool v => .bool v
  | .app f x => .app (redirect eq r i h f) (redirect eq r i h x)
  | .lam t => .lam (redirect eq r i.succ h t)

variable (eq : F.SymbolEq) (c : F.Const Op.structural.scheme) (A : Ty n)

def ref : Ref F n := ⟨Op.structural.scheme, c, fun _ => A⟩

variable (t : Term F Γ a)

/-- Abstract the chosen ground comparison before allocating slots. -/
def body : Term F (Γ.push (Library.Basic.cmpTy A)) a :=
  redirect eq (ref c A) 0 rfl (Indreln.Binders.rename (Directives.Inline.shift Γ _) t)

abbrev template := Term.lam (body eq c A t)
abbrev layout := Lem.ToHOL.layout (template eq c A t)
abbrev binding := Lem.ToHOL.binding (template eq c A t)

theorem covers : Lem.ToHOL.Covers (layout eq c A t).types a :=
  (Lem.ToHOL.covers_arr.mp ((Lem.ToHOL.represents_term (template eq c A t)).covers
    (Lem.ToHOL.fits (template eq c A t)).covers)).2

theorem typedBody {sig Δ B C u} (h : HOLLight.HasType sig Δ (.lam B u) (.arr B C)) :
    HOLLight.HasType sig (B :: Δ) u C := by cases h; assumption

/-- Use the shared compiler's binder and slot allocation and open the result
with native HOL equality. No semantic value is inspected by this pass. -/
def checked : HOLLight.Checked (layout eq c A t).sig [] (ty (layout eq c A t).types a) :=
  let q := Lem.ToHOL.checked (template eq c A t)
  let X := (layout eq c A t).types
  let u := Lem.ToHOL.emit X (fun k _ => k) 1 0 (body eq c A t)
  ⟨u.open (.const (.eq (ty X A))), (typedBody q.typing).open (.const (.eq q.typing.wf.1.1))⟩

/-- Trueprop with free names for the original locals, as in the HOL sequent corridor. -/
def sentence (p : Term F Γ .bool) : Isabelle.Pure.Sentence (layout eq c A p).sign :=
  ⟨.trueprop (checked eq c A p).term, (checked eq c A p).typing⟩

end Silmaril.Logic.Lem.ToIsabelle.Basic.Inline
