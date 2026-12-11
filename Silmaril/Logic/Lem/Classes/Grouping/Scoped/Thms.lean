module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Grouping.Scoped.Reader

/-! # Scoped operands justify the exact selected dictionary application -/

public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped
open Core Lem.Reconstruction Lem.Reconstruction.Expression
open Classes.Reconstruction
open Elaboration (World Namespace Component)
open Elaboration.Shape (Locals)
variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {b : Ty ps.length}
    {δ : Locals Γ}

/-- For any profile of children, including a sum of extensions, the
ordered keys give a keyed application using the extrinsic typing
judgment in the same scope. No intermediate carrier is decoded. -/
theorem application {X : Forms ps} {keys : Shape.Schemes} {R : Shape.Rule X} {f x : Surface.Expr}
    (c : Indexed.Call w ctx ns ps ls Γ f x b) {k : TupleShape.Key b}
    (ts : ∀ i, Tree w.lookup ns ps X ls Γ (c.args.get i).val (c.operands.domain i))
    (emit : Handler X (Site.Code w.frag))
    {children : ∀ i, Shape.Keys (c.operands.sites ls Γ i)}
    (h : indexed (.call c) (δ, k) children)
    (tracked : ∀ i, Shape.Tracks keys R (ts i) (children i).1 (children i).2) :
    Adapter.KeyedApplication w ctx ns ps ls Γ (Shape.Typed (registered w.lookup) keys ns ps R ls Γ) δ
      (.app f x) k (c.operands.apply (c.ref.dicts.code w.data) (fun i => (ts i).emit emit))
      (c.operands.premises (fun i => (ts i).emit emit)) :=
  Proofs.application c ts emit h tracked

/-- Extract both the actual scope and the checked application at a
node of the scoped profile. The selection in `c` is the one in the
emitted term. -/
theorem tracked_call {keys : Shape.Schemes} {f x : Surface.Expr}
    (c : Indexed.Call w ctx ns ps ls Γ f x b) (locals : Locals Γ) {k : TupleShape.Key b}
    (ts : ∀ i, Tree w.lookup ns ps (Form w ctx ns ps) ls Γ (c.args.get i).val (c.operands.domain i))
    (h : Shape.Tracks keys rule (.form (X := Form w ctx ns ps) (.call c, locals) ts) δ k) :
    locals = δ ∧ k = c.inst.result ∧
    Adapter.KeyedApplication w ctx ns ps ls Γ (Shape.Typed (registered w.lookup) keys ns ps
      (rule (w := w) (ctx := ctx) (ns := ns)) ls Γ) δ (.app f x) k
      (c.operands.apply (c.ref.dicts.code w.data) (fun i => (ts i).emit code))
      (c.operands.premises (fun i => (ts i).emit code)) := by
  obtain ⟨ks, ⟨same, grouping⟩, children⟩ := h
  exact ⟨same, grouping.1, application c ts code grouping children⟩

theorem licensed {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context) :
    Licensed w ns (X := Form w ctx ns ps) code ready :=
  Proofs.licensed i on hs

theorem realizes {T : TypeModel} (M : @Model T w.frag) (θ : TyEnv ps.length)
    (hd : M.reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M θ code ready (meaning M θ) :=
  Proofs.realizes M θ hd

end Silmaril.Logic.Lem.Classes.Grouping.Scoped
