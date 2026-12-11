module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Defs

public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.Proofs
open Core Lem.Reconstruction Lem.Reconstruction.Expression
open Classes.Reconstruction
open Elaboration (World Namespace Component Extension)
open Elaboration.Shape (Locals)
variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a b : Ty ps.length} {xs : List Surface.Expr}
    {δ : Locals Γ}

theorem domains (o : Indexed.Operands ps a xs b) {R : Elaboration.Shape.Judgment Γ}
    (ks : ∀ i, TupleShape.Key (o.domain i)) (valid : ∀ i, R δ (xs.get i).val (ks i)) :
    Adapter.Domains R δ a xs (List.ofFn fun i => (ks i).val) b := by
  induction o with
  | nil => exact .nil _
  | cons x t tail ih =>
    rw [List.ofFn_succ]
    exact .cons (ks 0) (valid 0) (ih (fun i => ks i.succ) (fun i => valid i.succ))

theorem application {X : Forms ps} {keys : Shape.Schemes} {R : Shape.Rule X} {f x : Surface.Expr}
    (c : Indexed.Call w ctx ns ps ls Γ f x b) {k : TupleShape.Key b}
    (ts : ∀ i, Tree w.lookup ns ps X ls Γ (c.args.get i).val (c.operands.domain i))
    (emit : Handler X (Site.Code w.frag))
    {children : ∀ i, Shape.Keys (c.operands.sites ls Γ i)}
    (h : indexed (.call c) (δ, k) children)
    (tracked : ∀ i, Shape.Tracks keys R (ts i) (children i).1 (children i).2) :
    Adapter.KeyedApplication w ctx ns ps ls Γ (Shape.Typed (registered w.lookup) keys ns ps R ls Γ) δ
      (.app f x) k (c.operands.apply (c.ref.dicts.code w.data) (fun i => (ts i).emit emit))
      (c.operands.premises (fun i => (ts i).emit emit)) := by
  obtain ⟨rfl, same, order⟩ := h
  apply c.application
  rw [← order]
  apply domains c.operands
  intro i
  exact (show (children i).1 = δ from same i) ▸ (tracked i).typing

theorem licensed {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context) :
    Licensed w ns (X := Form w ctx ns ps) code ready := by
  subst ctx
  intro q n qs tag ts ok below
  obtain ⟨tag, locals⟩ := tag
  cases tag with
  | call c =>
    let term := c.operands.apply (c.ref.dicts.code w.data) ts
    change Elaboration.Lowers w ns ps _ _ _ _ term.erase
    rw [← Term.map_id term]
    refine .step w (Extension.id w) policy _ _ on
      (i.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.mk w on i.notes (c.application ts (δ := locals) ok))) ?_
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    change Elaboration.Lowers w ns ps _ _ _ _ ((ts j).map (Hom.id _)).erase
    rw [Term.map_id]
    exact below j

theorem realizes {T : TypeModel} (M : @Model T w.frag) (θ : TyEnv ps.length)
    (hd : M.reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M θ code ready (meaning M θ) := by
  intro q n qs tag cs _
  obtain ⟨tag, _⟩ := tag
  cases tag with
  | call c =>
    funext ρ
    refine (c.operands.eval_apply _ cs M θ ρ).trans ?_
    rw [c.ref.dicts.eval hd]
    rfl

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.Proofs
