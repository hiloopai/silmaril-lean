module

public import Silmaril.SSA.MLIRSSA.CF.Graph.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Arith (Width Env Var)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Frame)
open CategoryTheory

variable {O : OpSignature} (ev : Eval O) {A B I R : List Width} {D : List (List Width)}
  {X Y J : SSA.Ctx (vocab O)}

theorem pairPure {S : SSA.Sig} (M : SSA.Interp S SSA.TypeModel.rel.{0})
    {X J : SSA.Ctx S} {T U : S.Ty} (x : SSA.Var X (.prod T U))
    (r : SSA.Rgn S (U :: T :: X) J) (d : M.ctx X) :
    M.interpL (SSA.Rgn.letpair (ε := .pure) (.var x) r).tr d =
      M.interpL r.tr ((d, (M.var x d).1), (M.var x d).2) := by
  rw [SSA.Rgn.tr, M.interpL_C, M.interp_pure, SSA.TypeModel.rel.pure_bind,
    SSA.Interp.interpL, M.interpL_ren, M.ren_lift, M.ren_lift, M.ren_wk,
    SSA.Interp.interpP, SSA.Interp.interpP]
  rfl

theorem agree_cons {w : Width} {x : SSA.Var X (.base w)} {ρ : Refs O A X}
    {v : Word w} {xs : Env A} {d : (interp ev).ctx X}
    (h : (interp ev).var x d = v) (hs : Agrees ev ρ xs d) :
    Agrees ev (consRef x ρ) (.cons v xs) d := by
  intro _ i
  cases i with
  | here => exact h
  | there j => exact hs j

theorem agree_append {ρ : Refs O A X} {σ : Refs O B X} {xs : Env A} {ys : Env B}
    {d : (interp ev).ctx X} (h : Agrees ev ρ xs d) (h' : Agrees ev σ ys d) :
    Agrees ev (appendRefs ρ σ) (xs.append ys) d := by
  induction xs with
  | nil => exact h'
  | cons _ _ ih => exact agree_cons ev (h .here) (ih (fun j => h (.there j)))

theorem unpack_eval (out : Set ((interp ev).ty (SSA.lty J).erase)) :
    (A : List Width) → (vs : Env A) → {X : SSA.Ctx (vocab O)} →
    (x : SSA.Var X (layout A)) → (d : (interp ev).ctx X) →
    (interp ev).var x d = payload vs →
    (k : ∀ {Y}, SSA.Ren X Y → Refs O A Y → SSA.Rgn (vocab O) Y J) →
    (∀ {Y} (τ : SSA.Ren X Y) (ρ : Refs O A Y) (d' : (interp ev).ctx Y),
      (∀ {T} (v : SSA.Var X T), (interp ev).var (τ v) d' = (interp ev).var v d) →
      Agrees ev ρ vs d' → (interp ev).interpL (k τ ρ).tr d' = out) →
    (interp ev).interpL (unpack A x k).tr d = out
  | [], .nil, _, _, d, _, _, hk => hk _ _ d (fun _ => rfl) (fun i => nomatch i)
  | [_], .cons _ .nil, _, _, d, hx, _, hk =>
      hk _ _ d (fun _ => rfl) (agree_cons ev (xs := .nil) (ρ := noRefs) hx (fun i => nomatch i))
  | u :: w :: ws, .cons v vs, X, x, d, hx, k, hk => by
      erw [unpack, pairPure, hx]
      refine unpack_eval out (w :: ws) vs (X := layout (w :: ws) :: .base u :: X)
        .z ((d, v), payload vs) rfl _ ?_
      intro Y τ ρ d' he ha
      exact hk _ _ d' (fun i => he (.s (.s i))) (agree_cons ev (he (.s .z)) ha)

theorem tabulate_slot (P : (vocab O).Ty → Type) (f : ∀ {A}, Label D A → P (layout A))
    (l : Label D A) : tabulate P D f (slot O l) = f l := by
  induction l with
  | head => rfl
  | tail x ih => exact ih (fun y => f (.tail y))

theorem entry_eval (g : Graph O D I R) (x : Env I) :
    (interp ev).interpL (entry g).tr (initial ev x) = {reply ev (execute ev g.entry x)} := by
  refine unpack_eval ev _ I x .z (initial ev x) rfl _ ?_
  intro _ τ ρ d _ h
  exact lower_eval ev h g.entry

theorem successor_eval (g : Graph O D I R) (x : Env I) (fr : Frame (Label D)) :
    (interp ev).interpL (successors g (slot O fr.label)).tr (initial ev x, payload fr.args) =
      {reply ev (execute ev (g.block fr.label) (fr.args.append x))} := by
  rw [successors, tabulate_slot]
  refine unpack_eval ev _ I x (.s .z) (initial ev x, payload fr.args) rfl _ ?_
  intro _ τ σ d hτ hσ
  refine unpack_eval ev _ _ fr.args (τ .z) d (hτ .z) _ ?_
  intro _ υ ρ d' hυ hρ
  exact lower_eval ev (agree_append ev hρ (fun i => (hυ (σ i)).trans (hσ i))) (g.block fr.label)

end Silmaril.Proofs.MLIRSSA.CF
