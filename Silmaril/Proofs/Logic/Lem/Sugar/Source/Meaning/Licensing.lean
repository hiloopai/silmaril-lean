module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Code

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
open Core Pattern Reconstruction.Expression
open Elaboration (World Namespace Rules)

variable {ps : List String} {n : Nat} {qs : Fin n → Site ps} {l : Locals ps.length}
  {a b : Ty ps.length} {e : Surface.Expr} {es : List Surface.Expr}
  {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {R : Config M ps.length}

variable {cs : Terms F qs} {C : Child F ps.length}
    (h : ∀ {l e a} (u : Use qs l e a), C l e a (u.term cs))

include h in
private theorem items (us : Items qs l a es) : List.Forall₂ (fun e t => C l e a t) es (us.terms cs) := by
  induction us with
  | nil => exact .nil
  | cons u _ ih => exact .cons (h u) ih

include h in
private theorem range {s : Binder} {p : Pat M a} (d : Restriction qs R l s p) :
    Range R C l s (d.domain cs) p := by
  cases d with
  | name Q => exact .name
  | list u hp => exact .list (h u) hp.choose_spec
  | set Q u hp => exact .set (h u) hp.choose_spec
  | finite hd us hp => exact .finite hd (items h us) hp.choose_spec

include h in
private theorem query {bs : List Binder} {seen : List String} {q : Query a} (v : Binders qs R l seen bs q) :
    QueryOf R C l seen bs q (v.fill cs) := by
  induction v with
  | test x => exact .test (h x)
  | list x g => exact .list (h x) (h g)
  | set _ x g => exact .set (h x) (h g)
  | quant d f _ ih => exact .quant (range h d) f ih
  | collect x hp f _ ih => exact .collect (.list (h x) hp.choose_spec) f ih
  | image d f _ ih => exact .image (range h d) f ih

include h in
private theorem actions {bs : List (Surface.Pattern × Surface.Expr)} {m : MonadInfo F}
    (v : Actions qs R m b e l bs) : DoOf R C m b e l bs (v.fill cs) := by
  induction v with
  | done u => exact .done (h u)
  | bind x hp _ _ ih => exact .bind (h x) hp.choose_spec ih
  | bindCase _ x hp hm _ ih => exact .bindCase (h x) hp.choose_spec hm ih

include h in
theorem correspondence {src : Surface.ExprNode} (v : Form qs R l src a) :
    Adapter.handles src = true ∧ From R C l src (v.fill cs) := by
  cases v with
  | list us => exact ⟨rfl, .list (items h us)⟩
  | empty => exact ⟨rfl, .empty⟩
  | set _ us => exact ⟨rfl, .set (items h us)⟩
  | quant nz xs => exact ⟨rfl, .quant nz (query h xs)⟩
  | collect nz xs => exact ⟨rfl, .collect nz (query h xs)⟩
  | image xs => exact ⟨rfl, .image (query h xs)⟩
  | action hm xs => exact ⟨rfl, .action hm (actions h xs)⟩

variable {w : World} {ns : Namespace} {r : Rules} {target : Surface.Target} {p : Adapter.Profile}

private theorem moved {q q' : Site ps} (eq : q = q') (t : q.Code w.frag) (h : q.Lowered w ns t) :
    q'.Lowered w ns (cast (congrArg (Site.Code w.frag) eq) t) := by cases eq; exact h

private theorem linked {cs : Terms w.frag qs} (sub : ∀ i, (qs i).Lowered w ns (cs i)) (x : Use qs l e a) :
    linkedChild w ns ps l e a (x.term cs) :=
  ⟨(input l e a).ctx, ⟨_, moved x.same _ (sub x.index)⟩,
    (Sigma.mk.inj (Pattern.Linker.scope l).property.types).2.symm, (cast_heq _ _).symm⟩

theorem licensed (k : Adapter.Kit w.frame p.views)
    (policy : w.rules = some r) (incl : (Adapter.rules target p).Included r) :
    letI := w.types
    letI := k.observations
    let cfg := p.config w.frame ns ps k
    Licensed w ns (code cfg) (ready cfg) := by
  let _ := w.types
  let _ := k.observations
  rintro cfg ⟨ls, Γ, src, a⟩ n qs tag cs _ sub
  obtain ⟨handles, fromSrc⟩ := correspondence (linked sub) tag
  obtain ⟨args, valid, used⟩ := Adapter.premises fromSrc
  have step : Adapter.Step p w.frame ns ps ls Γ src a (code cfg (q := ⟨ls, Γ, src, a⟩) tag cs) args :=
    ⟨handles, k, _, used, cast_heq _ _⟩
  exact (Elaboration.Checked.adaptStep _ args policy (incl.2.2.2 _ _ _ _ _ _ _ _ _ step) valid).lowers

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
