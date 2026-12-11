module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Headers
public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Body
public import Silmaril.Logic.Lem.Classes.Reconstruction.Thms

/-! # Lexical methods in open Lem relation operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified
open Core Reconstruction.Expression
open Elaboration (World Namespace)
open Numeric.Class (Note Need)

variable {ns : Namespace} {ms : List Surface.Relation} {w : World} {T : TypeModel}

/-- Both inventories come from the preceding world. The installer
supplies the projections from the two class components. -/
structure Context (w : World) where
  site : Numeric.Adapter.Constrained.Site w
  notes : List Note

def Context.lookup (c : Context w) (ns : Namespace) :=
  Numeric.Class.Qualified.lookup ns c.notes (some c.site)

variable {c : Context w} (b : Headers ns (c.lookup ns) ms) (v : b.Index)

namespace Headers

/-- Symbolic forwarding. Equality of two widths or of two dictionary
types at a particular assignment cannot justify exchanging slots. -/
def forwards {p} (u : Numeric.Class.Qualified.Head w c.notes ns p b.base)
    (i : u.Index) (j : Fin b.needs.length) : Prop :=
  match u.need i, b.needs.get j with
  | .length k x _, .length l y _ => k = l ∧ u.sizes x = .var y
  | .ordinary x, .ordinary y => x.cls = y.cls ∧ u.types x.param = .param y.param
  | _, _ => False

/-- A visible qualified family or length-class selector, specialized
as in an ordinary numeric expression. Each actual argument comes
from a named and typed lexical slot. -/
inductive FamilyForm : Site b.params.types → {n : Nat} → (Fin n → Site b.params.types) → Type 1 where
  | use {ls Γ p a} (u : Numeric.Class.Qualified.Head w c.notes ns p b.base)
      (args : Binders.Ren (u.domains v.val) Γ) (pick : u.Index → Fin b.needs.length) (eq : u.result.erase v.val = a) :
      ls.finIdxOf? p.root.val = none →
      (∀ i, b.forwards u i (pick i) ∧ ls.finIdxOf? (b.needs.get (pick i)).name = some (args i).val ∧
        (args i).val.val + (pick i).val + 1 + ms.length = ls.length) →
      FamilyForm ⟨ls, Γ, .ident p, a⟩ Fin.elim0

def familyCode : Handler (b.FamilyForm v) (Site.Code w.frag)
  | _, _, _, .use u args _ eq .., _ => eq ▸ u.apply v.val v.property args.var

def familyValue (M : @Model T w.frag) (δ : TyEnv b.params.types.length) :
    Handler (b.FamilyForm v) (Site.Value δ)
  | _, _, _, .use u args _ eq .., _, ρ => eq ▸ u.value v.val v.property M δ (args.pull ρ)

theorem familyRealizes (M : @Model T w.frag) (δ : TyEnv b.params.types.length) :
    Realizes M δ (b.familyCode v) (fun _ _ => True) (b.familyValue v M δ) := by
  rintro _ _ _ ⟨u, args, _, rfl, _, _⟩ _ _
  exact funext fun ρ => (u.eval _ _ M δ _ ρ).trans (congrArg _ (funext (Binders.eval_var M δ args ρ)))

abbrev forms := Forms.sum (Classes.Reconstruction.Form w (c.site.inventory ns).context ns b.params.types)
  (b.FamilyForm v)

def code : Handler (b.forms v) (Site.Code w.frag) :=
  Handler.sum Classes.Reconstruction.code (b.familyCode v)

def ready : Condition (b.forms v) w.frag :=
  Condition.sum Classes.Reconstruction.ready (fun _ _ => True)

def value (M : @Model T w.frag) (δ : TyEnv b.params.types.length) : Handler (b.forms v) (Site.Value δ) :=
  Handler.sum (Classes.Reconstruction.meaning M δ) (b.familyValue v M δ)

theorem realizes (M : @Model T w.frag) (δ : TyEnv b.params.types.length) (data : M.reduct w.data = Data.model) :
    Realizes M δ (b.code v) (b.ready v) (b.value v M δ) :=
  Realizes.sum (Classes.Reconstruction.realizes M δ data) (b.familyRealizes v M δ)

end Headers
end Silmaril.Logic.Lem.Indreln.Source.Qualified
