module
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Tree

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Proofs
open Core Elaboration Reconstruction.Expression Library.Lists Library.Structural
variable {w : World} {s : Scope} {b : Source.Binding} (h : Header w s b)
  {I : TypeModel} {old : List TypeCtor} (m : (Maybe.group old).Realizes I)
  (M : Model w.frag) (δ : TyEnv 2)

private theorem label {ls : List String} {Γ : Ctx 2 ls.length} {u v : Surface.ExprNode} {t : Ty 2}
    (eq : u = v) (z : Expr h ls Γ v t) :
    (relabel h eq z).denote (ps := h.ps) M δ (meaning h m δ) = z.denote (ps := h.ps) M δ (meaning h m δ) := by
  cases eq; rfl

private theorem readVar {ls : List String} {Γ : Ctx 2 ls.length} (i : Fin ls.length) (x : String)
    (e : Surface.Expr) (v : Unfoldr.refers x e) (ok : ls.finIdxOf? x = some i) :
    (localRef h (Γ := Γ) i x e v ok).denote (ps := h.ps) M δ (meaning h m δ) = fun ρ => ρ i := by
  erw [localRef, label]; rfl

theorem step_eq (cons : ∀ σ, M _ h.sym σ = List.cons) (g : Val δ ty) (f : Val δ producer) (x : State δ) :
    (tree h).denote (ps := h.ps) M δ (meaning h m δ) ((((emptyEnv δ).push g).push f).push (a := .param 0) x) =
      (Unfoldr.next m δ f x).elim [] (fun q => q.1 :: g f q.2) := by
  let ρ := (((emptyEnv δ).push g).push f).push (a := .param 0) x
  have scr : (test h).denote (ps := h.ps) M δ (meaning h m δ) ρ = f x := by
    erw [test, label, Tree.denote, readVar, readVar]; rfl
  have nil : (miss h).denote (ps := h.ps) M δ (meaning h m δ) ρ = [] := by
    simp only [miss, label, Tree.denote]; rfl
  have yes (y : Item δ) (z : State δ) :
      (hit h).denote (ps := h.ps) M δ (meaning h m δ)
        ((ρ.push (a := .param 1) y).push (a := .param 0) z) = y :: g f z := by
    erw [hit, label, Tree.denote, Tree.denote, Tree.denote, readVar, recursiveCall, label,
      Tree.denote, Tree.denote, label, Tree.denote, readVar, readVar, readVar]
    change M _ h.sym (fun _ => δ 1) y (g f z) = _
    rw [cons]; rfl
  change (match Unfoldr.next m δ (fun _ => (test h).denote (ps := h.ps) M δ (meaning h m δ) ρ) x with
    | none => (miss h).denote (ps := h.ps) M δ (meaning h m δ) ρ
    | some (y,z) => (hit h).denote (ps := h.ps) M δ (meaning h m δ)
        ((ρ.push (a := .param 1) y).push (a := .param 0) z)) = _
  rw [scr]
  have same : Unfoldr.next m δ (fun _ => f x) x = Unfoldr.next m δ f x := rfl
  rw [same]
  cases Unfoldr.next m δ f x with
  | none => exact nil
  | some yz => exact yes yz.1 yz.2

theorem forced (f : Val δ producer) (x : State δ) :
    Acc (Follows (Unfoldr.next m δ f)) x ↔
    ∀ g k, Unfoldr.Law m g → Unfoldr.Law m k → g δ f x = k δ f x := by
  constructor
  · intro a g k hg hk
    have t := collect_trace _ x a
    exact (hg _ _ _ _ t).trans (hk _ _ _ _ t).symm
  · intro agree
    by_contra bad
    let a : Unfoldr.Outside := fun _ _ _ _ => []
    let b : Unfoldr.Outside := fun _ τ _ _ => [(τ 1).point]
    let A : Unfoldr.Supply a := ⟨_, rfl⟩
    let B : Unfoldr.Supply b := ⟨_, rfl⟩
    have e := agree _ _ (Unfoldr.supply_law m A) (Unfoldr.supply_law m B)
    simp only [Unfoldr.supply_eq m A, Unfoldr.supply_eq m B, complete, dite_eq_right bad] at e
    cases e

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Proofs
