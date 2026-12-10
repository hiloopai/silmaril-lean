module

public import Silmaril.Logic.Lem.Classes.Link.Defs

/-! # Class method projections as executable Lem globals -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes
open Core

def Class.signature (c : Class) (i : c.Field) : Qualified :=
  ⟨⟨1, (c.methods.get i).2⟩, [⟨c, 0⟩]⟩

theorem Class.field_param (c : Class) (i : c.Field) :
    c.field (.param 0) i = (c.methods.get i).2 :=
  (c.field_at i Ty.param).trans (Ty.subst_id _)

/-- The global installed for a class method takes one dictionary. -/
def Class.selector {F : Fragment} (c : Class) (i : c.Field) (ops : Hom Data.fragment F) :
    Body F (c.signature i).lower :=
  let Γ := Ctx.push (Fin.elim0 : Ctx 1 0) (c.dict (.param 0))
  let x : Term F Γ (c.dict (.param 0)) := .var 0
  let t : Term F Γ (c.methods.get i).2 := c.field_param i ▸ Dictionary.project ops x i
  .lam t

namespace Adapter
open Elaboration (Key World Extension Check reject)

def methodKey (c : Class) (i : c.Field) : Key := c.path.dropLast ++ [(c.methods.get i).1]

/-- An ordered sequence of fresh Core definitions. Each projection refers
only to the data operations of the preceding world. -/
inductive Projections (c : Class) : World → List c.Field → World → Prop where
  | nil (w) : Projections c w [] w
  | cons (w) (i) {is v} : w.lookup (methodKey c i) = none →
      Projections c (w.extend (methodKey c i) _ (c.selector i w.data)) is v →
      Projections c w (i :: is) v

def project (span : Surface.Span) (c : Class) (w : World) :
    (is : List c.Field) → Check (Σ v, {_ext : Extension w v // Projections c w is v})
  | [] => .ok ⟨w, .id w, .nil w⟩
  | i :: is =>
    let key := methodKey c i
    if h : (w.lookup key).isNone then do
      let body := c.selector i w.data
      let ⟨v, ext, proof⟩ ← project span c (w.extend key _ body) is
      have hf := Option.isNone_iff_eq_none.mp h
      return ⟨v, .comp (.add w key _ body hf) ext, .cons w i hf proof⟩
    else reject span "class method is already defined"

end Adapter
end Silmaril.Logic.Lem.Classes
