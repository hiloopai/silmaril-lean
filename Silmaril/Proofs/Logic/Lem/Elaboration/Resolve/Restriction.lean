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

theorem hint_iff (Γ : Ctx n d) (k : Restriction) (c : F.Const k.scheme)
    (xs : Inference.Expr F d) (p : Inference.Expr F (d + 1)) (b : Ty n) :
    (∃ l, Inference.forget l = k.hint c xs p ∧ HasType F Γ l b) ↔
    b = .bool ∧ ∃ a x y,
      Inference.forget x = xs ∧ HasType F Γ x (k.domain a) ∧
      Inference.forget y = p ∧ HasType F (Γ.push a) y .bool := by
  constructor
  · rintro ⟨l, hf, ht⟩
    cases l <;> simp only [Inference.forget, hint, reduceCtorEq] at hf
    rename_i f z
    obtain ⟨h1, hz⟩ := Inference.Expr.app.inj hf
    clear hf
    cases f <;> simp only [Inference.forget, reduceCtorEq] at h1
    rename_i op x
    obtain ⟨hc, hx⟩ := Inference.Expr.app.inj h1
    clear h1
    cases op <;> simp only [Inference.forget, reduceCtorEq] at hc
    rename_i r
    cases z <;> simp only [Inference.forget, reduceCtorEq] at hz
    rename_i a y
    obtain ⟨s, sym, σ⟩ := r
    cases hc
    cases ht with
    | app fn body =>
      cases fn with
      | app head dom =>
        have shape := (head.unique (.global _)).trans (instanceType k σ)
        obtain ⟨v, h⟩ := Ty.arr.inj shape
        obtain ⟨f, ret⟩ := Ty.arr.inj h
        rw [v] at dom
        rw [f] at body
        cases body with
        | lam ty => exact ⟨ret, _, _, _, hx, dom, Inference.Expr.lam.inj hz, ty⟩
  · rintro ⟨rfl, a, x, y, hx, tx, hy, ty⟩
    let r : Ref F n := ⟨k.scheme, c, fun _ => a⟩
    have op : HasType F Γ (.global r) (.arr (k.domain a) (.arr (.arr a .bool) .bool)) :=
      instanceType k (fun _ => a) ▸ .global r
    exact ⟨.app (.app (.global r) x) (.lam a y), by simp only [Inference.forget, hint, r, hx, hy],
      .app (.app op tx) (.lam ty)⟩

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

end Silmaril.Logic.Lem.Elaboration.Restriction.Proofs
