module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Proofs
open Core Elaboration Consumer
open Recursion.Spine.Ordered (inspect inspect_eval)
open Standard.VerifiedTargets.Emitted.Comparison (cond)
open ToIsabelle.Basic.Order (tags)
variable {w : World} (T : Standard.VerifiedTargets.Emitted.Order.Inputs w) (on : w.rules.isSome)
  (δ : TyEnv 1) {d} {Γ : Ctx 1 d} (ρ : @Env _ _ w.types δ Γ)
set_option maxRecDepth 4096

theorem named (o : Ordering) (s : Lists.Inline.Check.Symbol w (Directives.Linker.OrderingTokens.constructorKey o) constructor) :
    s.value (fun _ => ⟨Bool, false⟩) = labels T o := by
  apply T.view.eq_symm_apply.mpr
  exact ToIsabelle.Basic.Order.installed _ T.exported o s.found

private theorem tag_eval (o : Ordering) :
    letI := w.types; (tag T o).eval w.runtime δ ρ = labels T o :=
  named T o ⟨(T.ctor o).val, (T.ctor o).property⟩

include on in
private theorem cond_eval {a} (p : Term w.frag Γ .bool) (x y : Term w.frag Γ a) :
    letI := w.types
    (cond p x y).eval w.runtime δ ρ = if (show Bool from p.eval w.runtime δ ρ)
      then x.eval w.runtime δ ρ else y.eval w.runtime δ ρ := by
  simp only [Standard.VerifiedTargets.Emitted.Comparison.cond, Term.eval, Term.eval_map, w.dataLaw on]; rfl

include on in
private theorem hit_eval (o : Ordering) (x : Term w.frag Γ result) :
    letI := w.types
    (hit T o x).eval w.runtime δ ρ = true ↔ (labels T).symm (x.eval w.runtime δ ρ) = o := by
  let _ := w.types
  unfold hit; erw [cond_eval on]
  simp only [Term.eval]
  unfold Datatype.Group.useOp
  erw [show ∀ b : Bool, (if b then true else false) = b by decide, Term.eval_map, T.ops.agrees]
  have h := ToIsabelle.Basic.Order.test.{0} T.exported.layout Datatype.Adapter.anchor
    (fun _ => ⟨Bool, false⟩) (tags.symm o) (x.eval w.runtime δ ρ)
  rw [tags.apply_symm_apply] at h
  apply h.trans
  exact ⟨congrArg ULift.down, congrArg ULift.up⟩

private def select (x tail : Label w) : Label w :=
  match (labels T).symm x with
  | .lt => labels T .lt
  | .eq => tail
  | .gt => labels T .gt

include on in
private theorem rows_eval (x tail : Term w.frag Γ result) :
    letI := w.types
    (rows T x tail).eval w.runtime δ ρ = select T (x.eval w.runtime δ ρ) (tail.eval w.runtime δ ρ) := by
  let _ := w.types
  unfold rows select
  simp only [cond_eval on, tag_eval]
  have test (o : Ordering) : (show Bool from (hit T o x).eval w.runtime δ ρ) = true ↔
      (labels T).symm (x.eval w.runtime δ ρ) = o := hit_eval T on δ ρ o x
  cases e : (labels T).symm (x.eval w.runtime δ ρ) <;>
    simp only [test, e, reduceCtorEq, ↓reduceIte] <;> rfl

private abbrev Fn (w : World) (α : Type) := (α → α → Label w) → List α → List α → Label w

private def start {α : Type} : Fn w α :=
  fun _ _ ys => labels T (if ys.isEmpty then .eq else .lt)

private def roll {α : Type} (x : α) (p : List α × Fn w α) : List α × Fn w α :=
  (x :: p.1, fun c _ ys =>
    match ys with | [] => labels T .gt | y :: yt => select T (c x y) (p.2 c p.1 yt))

include on in
private theorem pick :
    letI := w.types
    (inspect w.data w.lists elem fn).eval w.runtime δ ρ =
      fun xs z c => List.casesOn (motive := fun _ => Fn w (δ 0).carrier) xs z c := by
  let _ := w.types
  funext xs z c
  exact inspect_eval w.data w.lists w.runtime (w.dataLaw on) (w.listsLaw on) δ ρ xs z c

include on in
private theorem base_eq :
    letI := w.types
    (base T).eval w.runtime δ ρ = start T := by
  let _ := w.types
  simp only [base, Term.eval, tag_eval]
  funext e xs ys
  erw [pick on δ]
  cases ys <;> rfl

include on in
private theorem step_eq :
    letI := w.types
    (step T).eval w.runtime δ ρ = roll T := by
  let _ := w.types
  simp only [step, Term.eval, Term.eval_map, w.dataLaw on, w.listsLaw on, rows_eval T on, tag_eval]
  funext x p
  apply Prod.ext
  · rfl
  · funext c xs ys
    change (inspect w.data w.lists elem fn).eval w.runtime δ (((((ρ.push x).push p).push c).push xs).push ys) ys _ _ c xs ys = _
    erw [pick on δ]
    cases ys <;> rfl

private theorem recur {α} (xs : List α) (c : α → α → Label w) (l ys : List α) :
    (xs.foldr (roll T) ([], start T)).2 c l ys =
      labels T (List.compareLex (fun x y => (labels T).symm (c x y)) xs ys) := by
  induction xs generalizing l ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      let p := xs.foldr (roll T) ([], start T)
      change select T (c x y) (p.2 c p.1 ys) = _
      erw [ih, List.compareLex_cons_cons]
      unfold select
      cases (labels T).symm (c x y) <;> rfl

include on in
theorem equation (v : Checked T) (c : (δ 0).carrier → (δ 0).carrier → Label w) (xs ys : List (δ 0).carrier) :
    w.runtime _ v.sym δ c xs ys = labels T (List.compareLex (fun x y => (labels T).symm (c x y)) xs ys) := by
  let _ := w.types
  rw [v.agrees]
  simp only [body, Term.value, Term.eval, Term.eval_map, w.dataLaw on, w.listsLaw on, base_eq T on, step_eq T on]
  erw [Term.eval_map, w.listsLaw on]
  exact recur T xs c xs ys

end Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Proofs
