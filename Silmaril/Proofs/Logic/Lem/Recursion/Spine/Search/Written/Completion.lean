module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Views

/-! # From the local source step to the first matching payload -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Proofs
open Core Elaboration Reconstruction.Expression
open Recursion.Clauses.Written (Assumptions Meanings)
variable {t : Surface.Target} {w v : World} {s : Scope} {b : Source.Binding} {e : Extension w v}
  (g : Reading t e s b) {I : TypeModel} {M : @Model I w.frag} {m : Meanings g.lex s [] I}
  (δ : TyEnv 0) (h : Views g.origin.plan M)
  (miss : Val δ g.origin.k → Val δ g.origin.v) (f : Val δ g.oracle)

private theorem step (x : Val δ g.origin.a) (xs : List (Val δ g.origin.a)) (q : Val δ g.origin.k) :
    g.subject.step δ (g.origin.plan.make.value M δ) miss (g.origin.plan.compare.eval M δ) f (x :: xs) q =
      (h.plan.candidate δ q x).getD (f xs q) := by
  classical
  unfold Subject.step
  dsimp only
  split
  next hit =>
    have yes := (h.plan.candidate_iff δ q x _).mpr hit.choose_spec
    rw [yes]
    rfl
  next bad =>
    cases hc : h.plan.candidate δ q x with
    | none => rfl
    | some y => exact (bad ⟨y, (h.plan.candidate_iff δ q x y).mp hc⟩).elim

theorem rows_iff (ok : Assumptions g.lex s [] M m) :
    g.Equation δ miss M m f ↔ f [] = miss ∧ h.plan.Equations δ f := by
  let K : Handler (Forms.sum g.subject.Match (g.lex.forms s [])) (@Site.Value [] I δ) :=
    Handler.sum (g.subject.dispatch δ (g.origin.plan.make.value M δ) miss) (m δ)
  have test := (g.test.tree.denote_mapForms M δ Forms.right K).trans (g.test.eval ok.1 ok.2.1 (ok.2.2 δ)).symm
  have one : g.Equation δ miss M m f ↔ ∀ xs q, f xs q =
      g.subject.step δ (g.origin.plan.make.value M δ) miss (g.origin.plan.compare.eval M δ) f xs q :=
    forall_congr' fun xs => forall_congr' fun q => Iff.of_eq
      (congrArg (fun guard => f xs q = g.subject.step δ (g.origin.plan.make.value M δ) miss guard f xs q) test)
  rw [one, ← h.plan.cons_iff δ f]
  have cons (x : Val δ g.origin.a) (xs : List (Val δ g.origin.a)) (q : Val δ g.origin.k) :=
    (step g δ h miss f x xs q).trans (h.plan.step_eq δ q x (f xs)).symm
  constructor
  · exact fun run => ⟨funext (run []), funext fun x => funext fun xs => funext fun q =>
      (run (x :: xs) q).trans (cons x xs q)⟩
  · rintro ⟨nil, more⟩ (_ | ⟨x, xs⟩) q
    · exact congrFun nil q
    · exact (congrFun (congrFun (congrFun more x) xs) q).trans (cons x xs q).symm

end Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Proofs
