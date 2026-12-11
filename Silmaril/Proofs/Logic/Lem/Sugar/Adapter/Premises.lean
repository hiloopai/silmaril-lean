module

public import Silmaril.Logic.Lem.Sugar.Adapter.Defs

public section
namespace Silmaril.Logic.Lem.Sugar.Adapter.Proofs
open Core Pattern Source

open Elaboration (Frame Namespace Entry)

variable {F : Fragment} {m : MonadInfo F}

private theorem resolved {t : Ty 1} {r b : Entry F} (h : monadInfo t r b = some m) :
    t = m.t ∧ r = ⟨_, m.ret⟩ ∧ b = ⟨_, m.bind⟩ := by
  obtain ⟨a, c⟩ := r
  obtain ⟨s, u⟩ := b
  dsimp [monadInfo] at h
  split at h
  next he =>
    subst a
    split at h
    next hb => subst s; cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
    next =>
      split at h
      next hb => subst s; cases Option.some.inj h; exact ⟨rfl, rfl, rfl⟩
      next => cases h
  next => cases h

theorem exports {p : Profile} {f : Frame} {ns : Namespace}
    {path : Surface.Path} {info : MonadInfo f.frag}
    (h : p.resolveMonad f ns path = some info) : Exports f ns path info := by
  simp only [Profile.resolveMonad, bind, Option.bind_eq_some_iff] at h
  obtain ⟨md, _, t, _, r, hr, u, hu, b, hb, v, hv, ok⟩ := h
  obtain ⟨ht, rfl, rfl⟩ := resolved ok
  exact ⟨md.val, r, b, md.property, ht ▸ t.property, hr, hu, hb, hv⟩

theorem fromDo {p : Profile} {f : Frame} {ns : Namespace} {ps : List String}
    {k : Kit f p.views} {C : Child f.frag ps.length} {l : Locals ps.length} {a : Ty ps.length}
    {e : @Expr f.types k.observations _ _ f.runtime l a}
    {path : Surface.Path} {bs : List (Surface.Pattern × Surface.Expr)} {r : Surface.Expr}
    (h : From (O := k.observations) (p.config f ns ps k) C l (.doBlock path bs r) e) :
    ∃ m b, Exports f ns path m ∧ ∃ eq : a = applyT m.t b,
      DoOf (O := k.observations) (p.config f ns ps k) C m b r l bs (eq ▸ e) := by
  cases h with
  | neg op _ => cases op
  | binary op _ _ => cases op
  | action hm hs => exact ⟨_, _, exports hm, rfl, hs⟩

theorem locals_context {n : Nat} (ls : List String) (Γ : Ctx n ls.length) :
    context (locals ls Γ) = ⟨ls.length, Γ⟩ := by
  induction ls with
  | nil => exact congrArg (Sigma.mk 0) (funext fun i => i.elim0)
  | cons x xs ih =>
    let push : Context n → Context n := fun c => ⟨c.1+1, c.2.push (Γ 0)⟩
    refine (congrArg push (ih fun i => Γ i.succ)).trans ?_
    exact congrArg (Sigma.mk (xs.length + 1)) (funext fun i => Fin.cases rfl (fun _ => rfl) i)

variable {w : Elaboration.World} {ns : Elaboration.Namespace} {ps : List String}
  {l : Locals ps.length} {src : Surface.Expr} {a : Ty ps.length} {t : Term w.frag l.ctx a}

private def Supported (w : Elaboration.World) (ns : Elaboration.Namespace) (ps : List String)
    (P : Child w.frag ps.length → Prop) : Prop :=
  ∃ cs, Valid w ns ps cs ∧ ∀ ds, cs ⊆ ds → P (Used ds)

private theorem one (h : linkedChild w ns ps l src a t) :
    Supported w ns ps (fun C => C l src a t) := by
  obtain ⟨Γ, u, hg, hu⟩ := h
  refine ⟨[u.premise], ?_, fun ds sub => ⟨Γ, u.term, hg, hu, sub (.head _)⟩⟩
  intro c hc
  cases List.mem_singleton.mp hc
  exact u.lowers

private theorem noneNeeded {P : Child w.frag ps.length → Prop} (h : ∀ C, P C) :
    Supported w ns ps P :=
  ⟨[], (fun _ hc => nomatch hc), fun _ _ => h _⟩

private theorem Supported.map {P Q : Child w.frag ps.length → Prop}
    (p : Supported w ns ps P) (f : ∀ C, P C → Q C) : Supported w ns ps Q := by
  obtain ⟨cs, valid, h⟩ := p
  exact ⟨cs, valid, fun ds sub => f _ (h ds sub)⟩

private theorem Supported.both {P Q R : Child w.frag ps.length → Prop}
    (p : Supported w ns ps P) (q : Supported w ns ps Q) (f : ∀ C, P C → Q C → R C) :
    Supported w ns ps R := by
  obtain ⟨xs, hx, px⟩ := p
  obtain ⟨ys, hy, py⟩ := q
  refine ⟨xs ++ ys, fun c hc => (List.mem_append.mp hc).elim (hx c) (hy c), ?_⟩
  exact fun ds h => f _ (px ds fun _ he => h (List.mem_append_left _ he))
    (py ds fun _ he => h (List.mem_append_right _ he))

private theorem items {es : List Surface.Expr} {ts : List (Term w.frag l.ctx a)}
    (h : List.Forall₂ (fun e t => linkedChild w ns ps l e a t) es ts) :
    Supported w ns ps (fun C => List.Forall₂ (fun e t => C l e a t) es ts) := by
  induction h with
  | nil => exact noneNeeded fun _ => .nil
  | cons head _ ih => exact (one head).both ih fun _ x xs => .cons x xs

variable {T : TypeModel} [O : @Observations T] {M : Model w.frag}
  {R : Config M ps.length} {e : Expr M l a}

private theorem range {b : Binder} {d : Domain M l.ctx a} {p : Pat M a}
    (h : Range R (linkedChild w ns ps) l b d p) :
    Supported w ns ps (fun C => Range R C l b d p) := by
  cases h with
  | name => exact noneNeeded fun _ => .name
  | list x hp => exact (one x).map fun _ hx => .list hx hp
  | set x hp => exact (one x).map fun _ hx => .set hx hp
  | finite hd xs hp => exact (items xs).map fun _ hx => .finite hd hx hp

private theorem query {seen : List String} {bs : List Binder} {q : Query a}
    (h : QueryOf R (linkedChild w ns ps) l seen bs q e) :
    Supported w ns ps (fun C => QueryOf R C l seen bs q e) := by
  induction h with
  | test x => exact (one x).map fun _ hx => .test hx
  | list x g => exact (one x).both (one g) fun _ hx hg => .list hx hg
  | set x g => exact (one x).both (one g) fun _ hx hg => .set hx hg
  | quant x fresh _ ih => exact (range x).both ih fun _ hx hr => .quant hx fresh hr
  | collect x fresh _ ih => exact (range x).both ih fun _ hx hr => .collect hx fresh hr
  | image x fresh _ ih => exact (range x).both ih fun _ hx hr => .image hx fresh hr

private theorem action {m : MonadInfo w.frag} {bs : List (Surface.Pattern × Surface.Expr)}
    {e : Expr M l (applyT m.t a)} (h : DoOf R (linkedChild w ns ps) m a src l bs e) :
    Supported w ns ps (fun C => DoOf R C m a src l bs e) := by
  induction h with
  | done x => exact (one x).map fun _ hx => .done hx
  | bind x hp _ ih => exact (one x).both ih fun _ hx hr => .bind hx hp hr
  | bindCase x hp hc _ ih => exact (one x).both ih fun _ hx hr => .bindCase hx hp hc hr

theorem premises {node : Surface.ExprNode} (h : From R (linkedChild w ns ps) l node e) :
    ∃ cs, Valid w ns ps cs ∧ From R (Used cs) l node e := by
  have all : Supported w ns ps (fun C => From R C l node e) := by
    cases h with
    | neg op x => exact (one x).map fun _ hx => .neg op hx
    | binary op x y => exact (one x).both (one y) fun _ hx hy => .binary op hx hy
    | list xs => exact (items xs).map fun _ hx => .list hx
    | empty => exact noneNeeded fun _ => .empty
    | set xs => exact (items xs).map fun _ hx => .set hx
    | quant nonempty q => exact (query q).map fun _ hq => .quant nonempty hq
    | collect nonempty q => exact (query q).map fun _ hq => .collect nonempty hq
    | image q => exact (query q).map fun _ hq => .image hq
    | action m d => exact (action d).map fun _ hd => .action m hd
  obtain ⟨cs, hc, hs⟩ := all
  exact ⟨cs, hc, hs cs fun _ he => he⟩

private theorem same_eval {T : TypeModel} {F : Fragment} {n : Nat} {a : Ty n}
    (M : Model F) (δ : TyEnv n) {g d : Context n} (h : g = d)
    (t : Term F g.2 a) (v : Term F d.2 a) (ht : HEq t v) (ρ : Env δ g.2) :
    ∃ σ : Env δ d.2, HEq σ ρ ∧ t.eval M δ ρ = v.eval M δ σ := by
  cases h
  cases eq_of_heq ht
  exact ⟨ρ, .refl _, rfl⟩

theorem meaning {p : Profile} {f : Elaboration.Frame} {ls : List String}
    {Γ : Ctx ps.length ls.length} {node : Surface.ExprNode} {u : Term f.frag Γ a}
    {cs : List (Elaboration.Premise f.frag ps)} (h : Step p f ns ps ls Γ node a u cs) :
    Meaning p f ns ps ls Γ node a u cs := by
  let _ := f.types
  obtain ⟨_, k, e, he, ht⟩ := h
  let _ := k.observations
  refine ⟨k, e, he, fun δ ρ => ?_⟩
  obtain ⟨σ, hs, eq⟩ := same_eval f.runtime δ (locals_context ls Γ).symm u _ ht ρ
  exact ⟨σ, hs, fun v => eq ▸ e.lower_iff _ δ σ v⟩

variable {p : Profile} {v : Elaboration.World} {ls : List String}
  {Γ : Ctx ps.length ls.length} {node : Surface.ExprNode}

theorem transport (f : Elaboration.Extension w v) {t : Term w.frag Γ a}
    {cs : List (Elaboration.Premise w.frag ps)} (h : Meaning p w.frame ns ps ls Γ node a t cs) :
    Transported p f ns ps ls Γ node a t cs := by
  let _ := w.types
  obtain ⟨k, e, he, eval⟩ := h
  let _ := k.observations
  refine ⟨k, e, he, fun δ ρ => ?_⟩
  obtain ⟨σ, eq, spec⟩ := eval δ ρ
  have graph : ∀ y, (t.map f.hom).eval (v.runtimeAt f.types_eq) δ ρ = y ↔ e.Denotes δ σ y := by
    rw [Term.eval_map, f.runtime_reduct]
    exact spec
  refine ⟨σ, eq, graph, fun free z => ?_⟩
  rw [Core.ToHOL.eval_iff]
  constructor
  · exact fun hz => ⟨_, (graph _).mp rfl, hz⟩
  · rintro ⟨y, hy, hz⟩
    exact hz.trans (congrArg _ ((graph y).mpr hy).symm)

theorem origin {r : Elaboration.Rules} (owns : Governed p r)
    {code : Linked v.frag ps.length ls.length} (h : Elaboration.Lowers v ns ps ls Γ node a code)
    (hr : v.rules = some r) (hs : extensionOnly node = true) :
    Origin p v ns ps ls Γ node a code := by
  cases h with
  | adapter _ f _ _ policy why =>
    have eq := Option.some.inj (policy.symm.trans (f.rules_eq.symm.trans hr))
    rw [eq] at why
    exact ((owns _ _ _ _ _ _ hs _ _).1 why).elim
  | step u f _ t cs policy why children =>
    have eq := Option.some.inj (policy.symm.trans (f.rules_eq.symm.trans hr))
    rw [eq] at why
    exact ⟨u, f, t, cs, rfl, meaning ((owns u.frame ns ps ls Γ node hs a t).2 cs why), children⟩
  | _ => cases hs

end Silmaril.Logic.Lem.Sugar.Adapter.Proofs
