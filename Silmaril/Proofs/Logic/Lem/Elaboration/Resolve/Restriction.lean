module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Proposal
public import Silmaril.Logic.Lem.Core.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Restriction.Proofs
open Core

variable {F : Fragment} {d n : Nat}

private theorem instanceType (k : Restriction) (σ : Fin 1 → Ty n) :
    k.scheme.body.subst σ = .arr (k.domain (σ 0)) (.arr (.arr (σ 0) .bool) .bool) := by
  cases k <;> rfl

private abbrev Typed (Γ : Ctx n d) (e : Inference.Expr F d) (a : Ty n) :=
  ∃ l, Inference.forget l = e ∧ HasType F Γ l a

private theorem app (Γ : Ctx n d) (f x : Inference.Expr F d) (b : Ty n) :
    Typed Γ (.app f x) b ↔ ∃ a, Typed Γ f (.arr a b) ∧ Typed Γ x a := by
  constructor
  · rintro ⟨_, eq, h⟩
    cases h <;> simp only [Inference.forget, reduceCtorEq] at eq
    rename_i u t
    obtain ⟨e, r⟩ := Inference.Expr.app.inj eq
    exact ⟨_, ⟨_, e, t⟩, ⟨_, r, u⟩⟩
  · rintro ⟨_, ⟨t, rfl, ht⟩, ⟨u, rfl, hu⟩⟩
    exact ⟨.app t u, rfl, .app ht hu⟩

private theorem lam (Γ : Ctx n d) (p : Inference.Expr F (d+1)) (a b : Ty n) :
    Typed Γ (.lam p) (.arr a b) ↔ Typed (Γ.push a) p b := by
  constructor
  · rintro ⟨l, eq, h⟩
    cases l <;> simp only [Inference.forget, reduceCtorEq] at eq
    cases h with | lam ty => exact ⟨_, Inference.Expr.lam.inj eq, ty⟩
  · rintro ⟨t, rfl, ht⟩
    exact ⟨.lam a t, rfl, .lam ht⟩

private theorem global (Γ : Ctx n d) {s : Scheme} (c : F.Const s) (a : Ty n) :
    Typed Γ (.global c) a ↔ ∃ σ, a = s.body.subst σ := by
  constructor
  · rintro ⟨l, eq, h⟩
    cases l <;> simp only [Inference.forget, reduceCtorEq] at eq
    rename_i r
    obtain ⟨_, sym, σ⟩ := r
    cases eq
    exact ⟨σ, h.unique (.global _)⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨.global ⟨s, c, σ⟩, rfl, .global _⟩

theorem hint_iff (Γ : Ctx n d) (k : Restriction) (c : F.Const k.scheme)
    (xs : Inference.Expr F d) (p : Inference.Expr F (d + 1)) (b : Ty n) :
    (∃ l, Inference.forget l = k.hint c xs p ∧ HasType F Γ l b) ↔
    b = .bool ∧ ∃ a x y,
      Inference.forget x = xs ∧ HasType F Γ x (k.domain a) ∧
      Inference.forget y = p ∧ HasType F (Γ.push a) y .bool := by
  change Typed Γ _ _ ↔ _
  simp only [hint, app, global]
  constructor
  · rintro ⟨u, ⟨v, ⟨σ, eq⟩, x⟩, y⟩
    obtain ⟨dom, fn⟩ := Ty.arr.inj (eq.trans (instanceType k σ))
    obtain ⟨arg, ret⟩ := Ty.arr.inj fn
    subst u; subst v
    obtain ⟨x, hx, tx⟩ := x
    obtain ⟨y, hy, ty⟩ := (lam ..).mp y
    exact ⟨ret, σ (0 : Fin 1), x, y, hx, tx, hy, ty⟩
  · rintro ⟨rfl, a, x, y, hx, tx, hy, ty⟩
    exact ⟨.arr a .bool, ⟨k.domain a, ⟨fun _ => a, (instanceType k (fun _ => a)).symm⟩, ⟨x, hx, tx⟩⟩, (lam ..).mpr ⟨y, hy, ty⟩⟩

theorem proposal_iff {w : World} {ns : Namespace} (symbols : Hom w.frag F)
    (atom : Surface.Expr → Option (Entry w.frag))
    (predicate : (k : Restriction) → Option (F.Const k.scheme)) (fuel : Nat)
    (ls : List String) (Γ : Ctx n ls.length) (span : Surface.Span) (all : Bool)
    (binder : Surface.Binder Surface.Expr) (rest : List (Surface.Binder Surface.Expr))
    (body : Surface.Expr) (b : Ty n) :
    (∃ l, proposalTree w ns symbols atom predicate (fuel+1) ls ⟨span, .quant all (binder :: rest) body⟩ =
        some (Inference.forget l) ∧ HasType F Γ l b) ↔
    b = .bool ∧ ∃ k name domain c a x y,
      read ns binder = some (k, name, domain) ∧ predicate k = some c ∧
      proposalTree w ns symbols atom predicate fuel ls domain = some (Inference.forget x) ∧
      HasType F Γ x (k.domain a) ∧
      proposalTree w ns symbols atom predicate fuel (name.val :: ls)
        (if rest.isEmpty then body else ⟨span, .quant all rest body⟩) = some (Inference.forget y) ∧
      HasType F (Γ.push a) y .bool := by
  constructor
  · rintro ⟨l, h, ht⟩
    rw [proposalTree] at h
    obtain ⟨⟨k, x, dom⟩, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, a, s, t, rfl, hs, rfl, ht⟩ :=
      (hint_iff Γ k c u v b).mp ⟨l, (Option.some.inj h).symm, ht⟩
    exact ⟨rfl, k, x, dom, c, a, s, t, hk, hc, hu, hs, hv, ht⟩
  · rintro ⟨rfl, k, x, dom, c, a, s, t, hk, hc, hs, hx, ht, hy⟩
    obtain ⟨l, hl, how⟩ := (hint_iff Γ k c (Inference.forget s) (Inference.forget t) .bool).mpr
      ⟨rfl, a, s, t, rfl, hx, rfl, hy⟩
    refine ⟨l, ?_, how⟩
    rw [proposalTree]
    simp only [hk, hc, hs, ht, bind, Option.bind_some, hl, pure]

open PairImage

private theorem finish (Γ : Ctx n d) (op : Ops F) (p e : Inference.Expr F d) (out : Ty n) :
    Typed Γ (.app (.app (.global op.finish) p) e) out ↔
      ∃ v, out = Sugar.Sets.ty v ∧ Typed Γ p .bool ∧ Typed Γ e v := by
  simp only [app, global]
  constructor
  · rintro ⟨β, ⟨α, ⟨σ, he⟩, hp⟩, hy⟩
    obtain ⟨dom, tail⟩ := Ty.arr.inj he
    obtain ⟨arg, ret⟩ := Ty.arr.inj tail
    subst α; subst β
    exact ⟨σ (0 : Fin 1), ret, hp, hy⟩
  · rintro ⟨v, rfl, hp, he⟩
    exact ⟨v, ⟨.bool, ⟨fun _ => v, rfl⟩, hp⟩, he⟩

private theorem generator (Γ : Ctx n d) (op : Ops F)
    (xs : Inference.Expr F d) (body : Inference.Expr F (d+2)) (out : Ty n) :
    Typed Γ (.app (.app (.global op.bind) xs) (.lam (.lam body))) out ↔
      ∃ a b v, out = Sugar.Sets.ty v ∧ Typed Γ xs (Sugar.Sets.ty (.prod a b)) ∧
        Typed ((Γ.push a).push b) body (Sugar.Sets.ty v) := by
  simp only [app, global]
  constructor
  · rintro ⟨β, ⟨α, ⟨σ, he⟩, hx⟩, hb⟩
    obtain ⟨dom, tail⟩ := Ty.arr.inj he
    obtain ⟨arg, ret⟩ := Ty.arr.inj tail
    subst α; subst β
    exact ⟨_, _, _, ret, hx, (lam ..).mp ((lam ..).mp hb)⟩
  · rintro ⟨a, b, v, rfl, hx, hb⟩
    let σ : Fin 3 → Ty n := fun i => if i.val = 0 then a else if i.val = 1 then b else v
    exact ⟨.arr a (.arr b (Sugar.Sets.ty v)), ⟨_, ⟨σ, rfl⟩, hx⟩, (lam ..).mpr ((lam ..).mpr hb)⟩

private theorem one (Γ : Ctx n d) (op : Ops F)
    (xs : Inference.Expr F d) (body : Inference.Expr F (d+1)) (out : Ty n) :
    Typed Γ (.app (.app (.global op.bindOne) xs) (.lam body)) out ↔
      ∃ a v, out = Sugar.Sets.ty v ∧ Typed Γ xs (Sugar.Sets.ty a) ∧
        Typed (Γ.push a) body (Sugar.Sets.ty v) := by
  simp only [app, global]
  constructor
  · rintro ⟨β, ⟨α, ⟨σ, he⟩, hx⟩, hb⟩
    obtain ⟨dom, tail⟩ := Ty.arr.inj he
    obtain ⟨arg, ret⟩ := Ty.arr.inj tail
    subst α; subst β
    exact ⟨_, _, ret, hx, (lam ..).mp hb⟩
  · rintro ⟨a, v, rfl, hx, hb⟩
    let σ : Fin 2 → Ty n := fun i => if i.val = 0 then a else v
    exact ⟨.arr a (Sugar.Sets.ty v), ⟨_, ⟨σ, rfl⟩, hx⟩, (lam ..).mpr hb⟩

theorem callback_iff (Γ : Ctx n d) (op : PairImage.Ops F) (body : Inference.Expr F (d+2)) (out : Ty n) :
    (∃ l, Inference.forget l = .app (.global op.uncurry) (.lam (.lam body)) ∧ HasType F Γ l out) ↔
      ∃ a b c, out = .arr (.prod a b) c ∧
        ∃ l, Inference.forget l = body ∧ HasType F ((Γ.push a).push b) l c := by
  change Typed Γ _ out ↔ ∃ a b c, out = .arr (.prod a b) c ∧ Typed ((Γ.push a).push b) body c
  simp only [app, global]
  constructor
  · rintro ⟨α, ⟨σ, he⟩, hb⟩
    obtain ⟨dom, ret⟩ := Ty.arr.inj he
    subst α
    exact ⟨_, _, _, ret, (lam ..).mp ((lam ..).mp hb)⟩
  · rintro ⟨a, b, c, rfl, hb⟩
    let σ : Fin 3 → Ty n := fun i => if i.val = 0 then a else if i.val = 1 then b else c
    exact ⟨.arr a (.arr b c), ⟨σ, rfl⟩, (lam ..).mpr ((lam ..).mpr hb)⟩

theorem display_iff (Γ : Ctx n d) (c : F.Const display) (xs : Inference.Expr F d) (out : Ty n) :
    (∃ l, Inference.forget l = .app (.global c) xs ∧ HasType F Γ l out) ↔
      ∃ a, out = Sugar.Sets.ty a ∧ ∃ l, Inference.forget l = xs ∧ HasType F Γ l (.list a) := by
  change Typed Γ _ out ↔ ∃ a, out = Sugar.Sets.ty a ∧ Typed Γ xs (.list a)
  simp only [app, global]
  constructor
  · rintro ⟨α, ⟨σ, he⟩, hx⟩
    obtain ⟨dom, ret⟩ := Ty.arr.inj he
    subst α
    exact ⟨_, ret, hx⟩
  · rintro ⟨a, rfl, hx⟩
    exact ⟨.list a, ⟨fun _ => a, rfl⟩, hx⟩

theorem input_iff (op : Ops F) (child : Child F) (ls : List String) (Γ : Ctx n ls.length)
    (a : Ty n) (r : Input) :
    Reconstructs Γ (r.tree op child ls) (Sugar.Sets.ty a) ↔ r.Admits child ls Γ a := by
  cases r with
  | full =>
    obtain ⟨l, h, ht⟩ := (global Γ op.univ (Sugar.Sets.ty a)).mpr ⟨fun _ => a, rfl⟩
    exact ⟨fun _ => trivial, fun _ => ⟨l, congrArg some h.symm, ht⟩⟩
  | set xs => rfl
  | list xs =>
    simp only [Input.tree, Input.Admits]
    cases child ls xs with
    | none => simp [Reconstructs]
    | some term =>
      constructor
      · rintro ⟨l, h, ht⟩
        obtain ⟨v, e, l, he, hv⟩ :=
          (display_iff Γ op.members term _).mp ⟨l, (Option.some.inj h).symm, ht⟩
        have av : a = v := congrFun (eq_of_heq (Ty.named.inj e).2.2) 0
        exact ⟨l, congrArg some he.symm, av.symm ▸ hv⟩
      · rintro ⟨l, h, ht⟩
        obtain ⟨z, hz, ht⟩ :=
          (display_iff Γ op.members term _).mpr ⟨a, rfl, l, (Option.some.inj h).symm, ht⟩
        exact ⟨z, congrArg some hz.symm, ht⟩

theorem sequence (op : Ops F) (child : Child F) (pred elem : Surface.Expr)
    (ls : List String) (Γ : Ctx n ls.length) (gs : List Generator) (out : Ty n) :
    Reconstructs Γ (tree op child pred elem ls gs) out ↔ Typing child pred elem ls Γ gs out := by
  induction gs generalizing ls out with
  | nil =>
    constructor
    · rintro ⟨l, h, ht⟩
      rw [tree] at h
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, rfl, ⟨_, rfl, tp⟩, ⟨_, rfl, te⟩⟩ :=
        (finish Γ op p e out).mp ⟨l, (Option.some.inj h).symm, ht⟩
      exact .done ⟨_, hp, tp⟩ ⟨_, he, te⟩
    · intro h
      cases h with
      | done p e =>
        obtain ⟨p, hp, tp⟩ := p
        obtain ⟨e, he, te⟩ := e
        obtain ⟨l, eq, ht⟩ := (finish Γ op _ _ _).mpr ⟨_, rfl, ⟨p, rfl, tp⟩, ⟨e, rfl, te⟩⟩
        exact ⟨l, by simp only [tree, hp, he, bind, Option.bind_some, pure, eq], ht⟩
  | cons g gs ih =>
    constructor
    · rintro ⟨l, h, ht⟩
      cases g <;> rw [tree] at h <;>
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h <;>
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      · obtain ⟨a, t, v, rfl, ⟨_, rfl, tx⟩, ⟨_, rfl, tb⟩⟩ :=
          (generator Γ op x b out).mp ⟨l, (Option.some.inj h).symm, ht⟩
        exact .step ((input_iff ..).mp ⟨_, hx, tx⟩) ((ih ..).mp ⟨_, hb, tb⟩)
      · obtain ⟨a, v, rfl, ⟨_, rfl, tx⟩, ⟨_, rfl, tb⟩⟩ :=
          (one Γ op x b out).mp ⟨l, (Option.some.inj h).symm, ht⟩
        exact .one ((input_iff ..).mp ⟨_, hx, tx⟩) ((ih ..).mp ⟨_, hb, tb⟩)
    · intro h
      cases h with
      | one x b =>
        obtain ⟨x, hx, tx⟩ := (input_iff op ..).mpr x
        obtain ⟨b, hb, tb⟩ := (ih ..).mpr b
        obtain ⟨l, eq, ht⟩ := (one Γ op _ _ _).mpr ⟨_, _, rfl, ⟨x, rfl, tx⟩, ⟨b, rfl, tb⟩⟩
        exact ⟨l, by simp only [tree, hx, hb, bind, Option.bind_some, pure, eq], ht⟩
      | step x b =>
        obtain ⟨x, hx, tx⟩ := (input_iff op ..).mpr x
        obtain ⟨b, hb, tb⟩ := (ih ..).mpr b
        obtain ⟨l, eq, ht⟩ := (generator Γ op _ _ _).mpr ⟨_, _, _, rfl, ⟨x, rfl, tx⟩, ⟨b, rfl, tb⟩⟩
        exact ⟨l, by simp only [tree, hx, hb, bind, Option.bind_some, pure, eq], ht⟩

theorem imageSource {w : World} {ns : Namespace} (symbols : Hom w.frag F)
    (atom : Surface.Expr → Option (Entry w.frag))
    (predicate : (k : Restriction) → Option (F.Const k.scheme)) (op : Option (Ops F))
    (fuel : Nat) (ls : List String) (Γ : Ctx n ls.length) (span : Surface.Span)
    (bs : List (Surface.Binder Surface.Expr)) (pred elem : Surface.Expr) (out : Ty n) :
    Reconstructs Γ (proposalTree w ns symbols atom predicate (fuel+1) ls
        ⟨span, .comprehension false elem bs pred⟩ op) out ↔
    op.isSome ∧ ∃ gs, PairImage.read ns (Sugar.Source.setBinders ns ls elem bs) = some gs ∧
      Typing (fun names src => proposalTree w ns symbols atom predicate fuel names src op)
        pred elem ls Γ gs out := by
  rw [proposalTree]
  cases op <;> cases h : PairImage.read ns (Sugar.Source.setBinders ns ls elem bs) <;> simp [Reconstructs, h]
  exact sequence ..

end Silmaril.Logic.Lem.Elaboration.Restriction.Proofs
