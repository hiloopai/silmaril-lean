module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Thms

/-! # An overloaded Lem value at the source domain of a receiver -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Received
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace)

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {f x : Surface.Expr} {b : Ty ps.length}

/-- The operand names a single constrained value. Its whole plain
scheme fits the receiver's domain, including all tuple boundaries.
No lowered term enters this description of the specialization. -/
structure Operand (w : World) (ctx : Adapter.Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (x : Surface.Expr) (b : Ty ps.length) where
  path : Surface.Path
  origin : Adapter.Spine x.val path []
  ref : Reference w ctx ns ps ls Γ path
  body : Elaboration.Shape.Scheme ref.scheme
  declared : Adapter.SchemeAt ctx ns ref.key body
  domain : TupleShape.Key (ref.scheme.body.subst ref.args)
  result : TupleShape.Key b
  inst : Elaboration.Shape.Specialization body ref.args [] (ref.scheme.body.subst ref.args) (some domain)
  chosen : ∀ i, Grouping.Choice ref.entries (inst.args (ref.symbol.needs.get i).param).val (ref.dicts.tree i)

variable (v : Operand w ctx ns ps ls Γ x b)

def Operand.Receives (f : Surface.Expr) : Prop :=
  Elaboration.Shape.Grouping w ns ps ls Γ (.empty Γ) f.val (.arr v.domain.val v.result.val)

def Operand.rule (h : v.Receives f) : Adapter.KeyedReference w ctx ns ps ls Γ (.empty Γ) f x b :=
  let a := v.ref
  ⟨v.path, a.key, v.origin, a.free, a.resolved, a.scheme, a.symbol, a.exposed, v.body, v.declared,
    a.args, v.domain, v.result, h, v.inst, a.entries, a.installed, a.dicts.term,
    fun i => ⟨a.dicts.tree i, v.chosen i, a.dicts.builds i⟩⟩

/-- The exact receiver must have its own reading in the same scope.
The operand's zero-argument spine retains any written parentheses. -/
inductive Form (w : World) (ctx : Adapter.Context) (ns : Namespace) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | pass {ls : List String} {Γ : Ctx ps.length ls.length} {x : Surface.Expr} {b : Ty ps.length}
      (f : Surface.Expr) (v : Operand w ctx ns ps ls Γ x b) :
      Form w ctx ns ps ⟨ls, Γ, .app f x, b⟩
        (fun _ : Fin 1 => ⟨ls, Γ, f.val, .arr (v.ref.scheme.body.subst v.ref.args) b⟩)

def ready {F : Fragment} : Condition (Form w ctx ns ps) F
  | _, _, _, .pass f v, _ => v.Receives f

def code : Handler (Form w ctx ns ps) (Site.Code w.frag)
  | _, _, _, .pass _ v, us => .app (us 0) (v.ref.dicts.code w.data)

def meaning {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) :
    Handler (Form w ctx ns ps) (Site.Value δ)
  | _, _, _, .pass _ v, us => fun ρ => us 0 ρ (v.ref.dicts.meaning M δ ρ)

def mapped {F : Fragment} (g : Hom w.frag F) : Handler (Form w ctx ns ps) (Site.Code F)
  | _, _, _, .pass _ v, us => .app (us 0) ((v.ref.dicts.code w.data).map g)

def mappedReady {F : Fragment} (g : Hom w.frag F) : Condition (Form w ctx ns ps) F :=
  fun {_ _ sites} tag ts => ready tag ts ∧
    ∃ us : ∀ i, (sites i).Code w.frag, ∀ i, (us i).map g = ts i

end Silmaril.Logic.Lem.Classes.Reconstruction.Received
