module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Thms

/-! # Source applications whose instantiation depends on tuple grouping -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Indexed
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace Premise)

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a b : Ty ps.length} {xs : List Surface.Expr}

/-- The arrow decomposition puts one child at each original operand,
even when two operands have the same expression or type. -/
inductive Operands (ps : List String) : Ty ps.length → List Surface.Expr → Ty ps.length → Type where
  | nil (b : Ty ps.length) : Operands ps b [] b
  | cons {t b : Ty ps.length} {xs : List Surface.Expr} (x : Surface.Expr) (a : Ty ps.length) (rest : Operands ps t xs b) :
      Operands ps (.arr a t) (x :: xs) b

namespace Operands

def domain : {a : Ty ps.length} → {xs : List Surface.Expr} → Operands ps a xs b → Fin xs.length → Ty ps.length
  | _, _, .nil _, i => i.elim0
  | _, _, .cons _ a k, i => Fin.cases a k.domain i

def sites (o : Operands ps a xs b) (ls : List String) (Γ : Ctx ps.length ls.length) (i : Fin xs.length) : Site ps :=
  ⟨ls, Γ, (xs.get i).val, o.domain i⟩

variable {F : Fragment}

def apply : {a : Ty ps.length} → {xs : List Surface.Expr} → (o : Operands ps a xs b) →
    Term F Γ a → (∀ i, Term F Γ (o.domain i)) → Term F Γ b
  | _, _, .nil _, f, _ => f
  | _, _, .cons _ _ k, f, us => k.apply (.app f (us 0)) (fun i => us i.succ)

def values {T : TypeModel} (δ : TyEnv ps.length) :
    {a : Ty ps.length} → {xs : List Surface.Expr} → (o : Operands ps a xs b) →
    @Val _ T δ a → (∀ i, @Val _ T δ (o.domain i)) → @Val _ T δ b
  | _, _, .nil _, f, _ => f
  | _, _, .cons _ _ k, f, vs => k.values δ (f (vs 0)) (fun i => vs i.succ)

def premises (o : Operands ps a xs b) (us : ∀ i, Term F Γ (o.domain i)) : List (Premise F ps) :=
  List.ofFn fun i => ⟨ls, Γ, (xs.get i).val, o.domain i, us i⟩

end Operands

/-- A shorter application prefix may not hide an ambiguous domain. -/
def clearDomains {n : Nat} : Ty n → Bool
  | .arr a b => TupleShape.clear a && clearDomains b
  | _ => true

/-- The entire original application spine and one grouped specialization
for every operand, result and dictionary. Selection is indexed by the
original source type at each constrained parameter. -/
structure Call (w : World) (ctx : Adapter.Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (f x : Surface.Expr) (b : Ty ps.length) where
  remaining : clearDomains b
  path : Surface.Path
  args : List Surface.Expr
  origin : Adapter.Spine (.app f x) path args
  ref : Reference w ctx ns ps ls Γ path
  operands : Operands ps (ref.scheme.body.subst ref.args) args b
  scheme : Elaboration.Shape.Scheme ref.scheme
  declared : Adapter.SchemeAt ctx ns ref.key scheme
  domains : List (Ty ps.length)
  inst : Elaboration.Shape.Specialization scheme ref.args domains b (Elaboration.Shape.recover b)
  chosen : ∀ i, Grouping.Choice ref.entries (inst.args (ref.symbol.needs.get i).param).val (ref.dicts.tree i)

inductive Form (w : World) (ctx : Adapter.Context) (ns : Namespace) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | call {ls Γ f x b} (c : Call w ctx ns ps ls Γ f x b) :
      Form w ctx ns ps ⟨ls, Γ, .app f x, b⟩ (c.operands.sites ls Γ)

/-- Every operand must substantiate its key in the very same lexical
context. A projected Core type cannot establish this condition. -/
def ready {F : Fragment} : Condition (Form w ctx ns ps) F
  | _, _, _, .call (ls := ls) (Γ := Γ) (b := b) c, _ =>
    Adapter.Domains (Adapter.Inputs w ctx ns ps ls Γ) (.empty Γ) (c.ref.scheme.body.subst c.ref.args) c.args c.domains b

def code : Handler (Form w ctx ns ps) (Site.Code w.frag)
  | _, _, _, .call c, us => c.operands.apply (c.ref.dicts.code w.data) us

def meaning {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) :
    Handler (Form w ctx ns ps) (Site.Value δ)
  | _, _, _, .call c, children => fun ρ =>
    c.operands.values δ (c.ref.dicts.meaning M δ ρ) (fun i => children i ρ)

def mapped {F : Fragment} (f : Hom w.frag F) : Handler (Form w ctx ns ps) (Site.Code F)
  | _, _, _, .call c, us => c.operands.apply ((c.ref.dicts.code w.data).map f) us

/-- A step licensed in an earlier frame takes premises in that frame.
When used in a larger world, each child must be such a transported term. -/
def mappedReady {F : Fragment} (f : Hom w.frag F) : Condition (Form w ctx ns ps) F :=
  fun {_ _ sites} tag ts => ready tag ts ∧
    ∃ us : ∀ i, (sites i).Code w.frag, ∀ i, (us i).map f = ts i

end Silmaril.Logic.Lem.Classes.Reconstruction.Indexed
