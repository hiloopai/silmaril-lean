module

public import Silmaril.Logic.Lem.Standard.Denotation.Source.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Reading a mixed source clause from the checked installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration CrossTarget.Scheduled Reconstruction.Expression

/-- Strip only the explicit dictionary prefix. Do not unfold any
earlier definition, reduce a redex, or look for new instances. -/
def openArgs? {F : Fragment} {n : Nat} {b : Ty n} {l : Nat} {Γ : Ctx n l} :
    {k : Nat} → (ts : Ctx n k) → (u : Term F Γ (Ty.arrows ts b)) →
    Option {v : Term F (Indreln.Binders.under Γ ts) b // Classes.abstractArgs ts v = u}
  | 0, _, u => some ⟨u, rfl⟩
  | _+1, ts, .lam body => (openArgs? (Fin.tail ts) body).map (fun v => ⟨v.1, congrArg Term.lam v.2⟩)
  | _+1, _, _ => none

/-- Opening a genuine abstraction loses no arguments, even when the
dictionary list is empty or the body itself starts with a lambda. -/
theorem openArgs?_abstract {F : Fragment} {n l k : Nat} {Γ : Ctx n l} {b : Ty n}
    (ts : Ctx n k) (u : Term F (Indreln.Binders.under Γ ts) b) :
    openArgs? ts (Classes.abstractArgs ts u) = some ⟨u, rfl⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change (openArgs? (Fin.tail ts) (Classes.abstractArgs (Γ := Γ.push (ts 0)) (Fin.tail ts) u)).map _ = _
    erw [ih]; rfl

variable {w : World} {ns : Namespace} {ps : List String} {X : Forms ps}
  {code : Handler X (Reconstruction.Expression.Site.Code w.frag)} {ok : Condition X w.frag}

def Scoped.read? (reader : Read.Reader w ns code ok) (ls : List String) (e : Surface.ExprNode)
    {n l} {Γ : Ctx n l} {b : Ty n} (u : Term w.frag Γ b) :
    Option {r : Scoped w ns ps ls e X Γ b // r.meets code ok ∧ r.emit code = u} :=
  if h : n = ps.length ∧ l = ls.length then
    match n, l, h.1, h.2, Γ, b, u with
    | _, _, rfl, rfl, Γ, _, u => (reader ls Γ e u).map (fun a => ⟨.mk a.tree, a.meets, a.emits⟩)
  else none

variable {t ss} {d : CrossTarget.Spine t ss} {k} {a : Origin d k} (o : Original a)

/-- Use the common term-guided reader to check an independent vocabulary
at the exact RHS of a scheduled job. Failure is inconclusive. -/
def readMixed? {X : Forms o.source.params} (code : Handler X (Reconstruction.Expression.Site.Code a.site.before.frag))
    (ok : Condition X a.site.before.frag) (ext : Read.Step a.site.before a.site.scope.visible code ok)
    (fuel := Read.depth o.source.rhs.val) :
    Option {r : Mixed o.source X // r.meets code ok ∧
      Classes.abstractArgs (a.q.domains Ty.param) (r.emit code) = o.body.term} := do
  if o.body.mixed then
    let some body := openArgs? (a.q.domains Ty.param) o.body.term | none
    let reader := Read.read _ _ code ok ext fuel
    let r ← Scoped.read? reader (Classes.Adapter.slots a.q) o.source.rhs.val body.val
    return ⟨r.1, r.2.1, (congrArg (Classes.abstractArgs (a.q.domains Ty.param)) r.2.2).trans body.2⟩
  else none

end Silmaril.Logic.Lem.Standard.Denotation
