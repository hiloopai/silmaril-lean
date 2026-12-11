module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Code
public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Value
import Silmaril.Proofs.Logic.Lem.Sugar.Source.Meaning.Value

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
open Core Pattern Reconstruction.Expression
open Elaboration (Frame Premise Namespace)

variable {ps : List String} {n : Nat} {qs : Fin n → Site ps} {l : Locals ps.length}
  {a b : Ty ps.length} {e : Surface.Expr} {es : List Surface.Expr}
  {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {R : Config M ps.length}

variable {cs : Terms F qs} {C : Child F ps.length}
    (pick : ∀ {l e a t}, C l e a t → ∃ u : Use qs l e a, u.term cs = t)

include pick in
private theorem items {ts : List (Term F l.ctx a)} (h : List.Forall₂ (fun e t => C l e a t) es ts) :
    ∃ v : Items qs l a es, v.terms cs = ts := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons hu _ ih =>
    obtain ⟨u, rfl⟩ := pick hu
    obtain ⟨vs, rfl⟩ := ih
    exact ⟨.cons u vs, rfl⟩

include pick in
private theorem range {s : Binder} {d : Domain M l.ctx a} {p : Pat M a} (h : Range R C l s d p) :
    ∃ v : Restriction qs R l s p, v.domain cs = d := by
  cases h with
  | name => exact ⟨.name ‹_›, rfl⟩
  | list hu hp =>
    obtain ⟨u, rfl⟩ := pick hu
    exact ⟨.list u ⟨_, hp⟩, rfl⟩
  | set hu hp =>
    obtain ⟨u, rfl⟩ := pick hu
    exact ⟨.set ‹_› u ⟨_, hp⟩, rfl⟩
  | finite hd hu hp =>
    obtain ⟨v, rfl⟩ := items pick hu
    exact ⟨.finite hd v ⟨_, hp⟩, rfl⟩

include pick in
private theorem query {bs : List Binder} {seen : List String} {q : Query a} {t : Expr M l a}
    (h : QueryOf R C l seen bs q t) : ∃ v : Binders qs R l seen bs q, v.fill cs = t := by
  induction h with
  | test hu =>
    obtain ⟨x, rfl⟩ := pick hu
    exact ⟨.test x, rfl⟩
  | list hx hg =>
    obtain ⟨x, rfl⟩ := pick hx
    obtain ⟨g, rfl⟩ := pick hg
    exact ⟨.list x g, rfl⟩
  | set hx hg =>
    obtain ⟨x, rfl⟩ := pick hx
    obtain ⟨g, rfl⟩ := pick hg
    exact ⟨.set ‹_› x g, rfl⟩
  | quant hd f _ ih =>
    obtain ⟨d, rfl⟩ := range pick hd
    obtain ⟨r, rfl⟩ := ih
    exact ⟨.quant d f r, rfl⟩
  | collect hd f _ ih =>
    cases hd with
    | list hx hp =>
      obtain ⟨x, rfl⟩ := pick hx
      obtain ⟨r, rfl⟩ := ih
      exact ⟨.collect x ⟨_, hp⟩ f r, rfl⟩
  | image hd f _ ih =>
    obtain ⟨d, rfl⟩ := range pick hd
    obtain ⟨r, rfl⟩ := ih
    exact ⟨.image d f r, rfl⟩

include pick in
private theorem actions {bs : List (Surface.Pattern × Surface.Expr)} {m : MonadInfo F}
    {t : Expr M l (applyT m.t b)} (h : DoOf R C m b e l bs t) :
    ∃ v : Actions qs R m b e l bs, v.fill cs = t := by
  induction h with
  | done hu =>
    obtain ⟨x, rfl⟩ := pick hu
    exact ⟨.done x, rfl⟩
  | bind hu hp _ ih =>
    obtain ⟨x, rfl⟩ := pick hu
    obtain ⟨r, rfl⟩ := ih
    exact ⟨.bind x ⟨_, hp⟩ ‹_› r, rfl⟩
  | bindCase hu hp hm _ ih =>
    obtain ⟨x, rfl⟩ := pick hu
    obtain ⟨r, rfl⟩ := ih
    exact ⟨.bindCase _ x ⟨_, hp⟩ hm r, rfl⟩

private theorem noBool {ns : Namespace} {src : Surface.ExprNode} (h : Adapter.handles src = true) :
    boolCall? ns l src = none := by
  cases src <;> first | rfl | contradiction

include pick in
theorem recover {src : Surface.ExprNode} {t : Expr M l a} (ok : Adapter.handles src = true)
    (h : From R C l src t) : ∃ v : Form qs R l src a, v.fill cs = t := by
  cases h with
  | neg hc _ | binary hc _ _ => rw [noBool ok] at hc; cases hc
  | list hu =>
    obtain ⟨v, rfl⟩ := items pick hu
    exact ⟨.list v, rfl⟩
  | empty => exact ⟨.empty, rfl⟩
  | set hu =>
    obtain ⟨v, rfl⟩ := items pick hu
    exact ⟨.set ‹_› v, rfl⟩
  | quant nz h =>
    obtain ⟨v, rfl⟩ := query pick h
    exact ⟨.quant nz v, rfl⟩
  | collect nz h =>
    obtain ⟨v, rfl⟩ := query pick h
    exact ⟨.collect nz v, rfl⟩
  | image h =>
    obtain ⟨v, rfl⟩ := query pick h
    exact ⟨.image v, rfl⟩
  | action hm h =>
    obtain ⟨v, rfl⟩ := actions pick h
    exact ⟨.action hm v, rfl⟩

private theorem used {args : List (Premise F ps)} {t : Term F l.ctx a} (h : Adapter.Used args l e a t) :
    ∃ u : Use (fun i => site (args.get i)) l e a, u.term (fun i => (args.get i).term) = t := by
  obtain ⟨Γ, v, hΓ, hv, hi⟩ := h
  obtain ⟨i, hi⟩ := List.get_of_mem hi
  have he : Γ = (input l e a).ctx :=
    eq_of_heq (hΓ.trans (Sigma.mk.inj (Pattern.Linker.scope l).property.types).2)
  have same : site (args.get i) = input l e a := by rw [hi]; cases he; rfl
  have prev : HEq (args.get i).term v := by rw [hi]
  exact ⟨⟨i, same⟩, eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (prev.trans hv)))⟩

theorem observed {f : Frame} {ns : Namespace} {p : Adapter.Profile} {q : Site ps}
    {t : q.Code f.frag} {args : List (Premise f.frag ps)}
    (h : Adapter.Step p f ns ps q.locals q.ctx q.node q.type t args) :
    letI := f.types
    ∃ k : Adapter.Kit f p.views,
      letI := k.observations
      let cfg := p.config f ns ps k
      ∃ tag : forms cfg q (fun i => site (args.get i)),
        code cfg tag (fun i => (args.get i).term) = t := by
  let _ := f.types
  obtain ⟨ok, k, x, hx, eq⟩ := h
  let _ := k.observations
  obtain ⟨tag, rfl⟩ := recover used ok hx
  exact ⟨k, tag, eq_of_heq ((cast_heq _ _).trans eq.symm)⟩

variable {p : Adapter.Profile} {ns : Namespace}

theorem installed {f : Frame} {q : Site ps} {t : q.Code f.frag} {args : List (Premise f.frag ps)}
    (h : Adapter.Step p f ns ps q.locals q.ctx q.node q.type t args) :
    letI := f.types
    ∃ k : Adapter.Kit f p.views,
      letI := k.observations
      let cfg := p.config f ns ps k
      ∃ tag : forms cfg q (fun i => site (args.get i)),
        ∀ {G} (g : Hom f.frag G) (N : Model G), N.reduct g = f.runtime →
        ∀ (δ : TyEnv ps.length) (children : ∀ i, (site (args.get i)).Code G),
          (∀ i, children i = (args.get i).term.map g) →
          (t.map g).eval N δ = value cfg δ tag (fun i => (children i).eval N δ) := by
  let _ := f.types
  obtain ⟨k, tag, rfl⟩ := observed h
  let _ := k.observations
  let cfg := p.config f ns ps k
  refine ⟨k, tag, ?_⟩
  intro G g N eq δ children same
  have moves {v : Site ps} (x : v.Code f.frag) : (x.map g).eval N δ = x.eval f.runtime δ := by
    funext ρ; rw [Term.eval_map, eq]
  have kids : (fun i => (children i).eval N δ) = (fun i => (args.get i).term.eval f.runtime δ) :=
    funext fun i => (congrArg (fun x => x.eval N δ) (same i)).trans (moves (v := site (args.get i)) _)
  rw [kids, moves]
  exact realizes δ cfg (ready cfg) tag _ trivial

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
