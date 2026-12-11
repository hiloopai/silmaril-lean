module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Defs

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Proofs
open Core Lem.Reconstruction.Expression
open Elaboration (Component Extension World Namespace)

variable {F G : Fragment} {T : TypeModel} {w z : World} {ctx : Adapter.Context}
    {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {a b : Ty ps.length} {xs : List Surface.Expr}

theorem applied (o : Operands ps a xs b) (u : Term F Γ a) (us : ∀ i, Term F Γ (o.domain i)) :
    Adapter.Applied ls Γ u xs (o.apply u us) (o.premises us) := by
  induction o with
  | nil => exact .nil _
  | cons x t k ih =>
    rw [Operands.premises, List.ofFn_succ]
    exact .cons (ih (.app u (us 0)) (fun i => us i.succ))

theorem map_apply (o : Operands ps a xs b) (u : Term F Γ a) (us : ∀ i, Term F Γ (o.domain i))
    (f : Hom F G) :
    (o.apply u us).map f = o.apply (u.map f) (fun i => (us i).map f) := by
  induction o with
  | nil => rfl
  | cons x t k ih => exact ih (.app u (us 0)) (fun i => us i.succ)

theorem eval_apply (o : Operands ps a xs b) (u : Term F Γ a) (us : ∀ i, Term F Γ (o.domain i))
    (M : @Model T F) (δ : TyEnv ps.length) (ρ : Env δ Γ) :
    (o.apply u us).eval M δ ρ = o.values δ (u.eval M δ ρ) (fun i => (us i).eval M δ ρ) := by
  induction o with
  | nil => rfl
  | cons x t k ih => exact ih (.app u (us 0)) (fun i => us i.succ)

theorem rule {f x : Surface.Expr} (c : Call w ctx ns ps ls Γ f x b)
    (us : ∀ i, Term w.frag Γ (c.operands.domain i))
    {R : Elaboration.Shape.Judgment Γ} {δ : Elaboration.Shape.Locals Γ}
    (ok : Adapter.Domains R δ (c.ref.scheme.body.subst c.ref.args) c.args c.domains b) :
    Adapter.KeyedApplication w ctx ns ps ls Γ R δ (.app f x)
      c.inst.result (c.operands.apply (c.ref.dicts.code w.data) us) (c.operands.premises us) := by
  exact .intro c.ref.symbol c.ref.args c.scheme c.inst c.ref.dicts.term c.origin c.ref.free
    c.ref.resolved c.ref.exposed c.declared c.ref.installed ok
    (fun i => ⟨c.ref.dicts.tree i, c.chosen i, c.ref.dicts.builds i⟩)
    (applied c.operands _ us)

theorem licensed_map {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context)
    (f : Extension w z) :
    Licensed z ns (X := Form w ctx ns ps) (mapped f.hom) (mappedReady f.hom) := by
  subst ctx
  intro q n qs tag ts ok below
  cases tag with
  | call c =>
    obtain ⟨valid, us, equals⟩ := ok
    have e := funext equals
    subst ts
    change Elaboration.Lowers z ns ps _ _ _ _
      (c.operands.apply ((c.ref.dicts.code w.data).map f.hom) (fun j => (us j).map f.hom)).erase
    erw [← map_apply c.operands (c.ref.dicts.code w.data) us f.hom]
    refine .step w f policy _ _ on
      (i.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.mk w on i.notes (rule (δ := .empty _) c us valid))) ?_
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact below j

theorem licensed {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context) :
    Licensed w ns (X := Form w ctx ns ps) code ready := by
  intro q n qs tag ts ok below
  have h := licensed_map i on hs (Extension.id w) tag ts
    ⟨ok, ts, fun j => Term.map_id (ts j)⟩ below
  cases tag with
  | call c =>
    change Elaboration.Lowers w ns ps _ _ _ _
      (c.operands.apply ((c.ref.dicts.code w.data).map (Hom.id _)) ts).erase at h
    rw [Term.map_id] at h
    exact h

theorem realizes (M : @Model T w.frag) (δ : TyEnv ps.length) (hd : M.reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ code ready (meaning M δ) := by
  intro q n qs tag cs _
  cases tag with
  | call c =>
    funext ρ
    refine (eval_apply c.operands _ cs M δ ρ).trans ?_
    rw [c.ref.dicts.eval hd]
    rfl

theorem realizes_map (f : Hom w.frag F) (M : @Model T F) (δ : TyEnv ps.length)
    (hd : (M.reduct f).reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ (mapped f) (mappedReady f) (meaning (M.reduct f) δ) := by
  intro q n qs tag cs _
  cases tag with
  | call c =>
    funext ρ
    refine (eval_apply c.operands _ cs M δ ρ).trans ?_
    rw [c.ref.dicts.eval_map f M hd]
    rfl

end Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Proofs
