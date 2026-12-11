module

public import Silmaril.Logic.Lem.Shallow.Checkpoint.Defs
import all Silmaril.Logic.Lem.Elaboration.Code.Check
import all Silmaril.Logic.Lem.Elaboration.Defs

/-! # Equality of staged and ordinary linker results -/

public section
namespace Silmaril.Logic.Lem.Shallow.Checkpoint.Proofs
open Elaboration
variable {α : Type 1}

private theorem assoc {A B C : Type _} (a : Check A) (b : A → Check B) (c : B → Check C) :
    (a.bind b).bind c = a.bind (fun x => (b x).bind c) := by cases a <;> rfl
private theorem left {A B : Type _} (a : A) (b : A → Check B) :
    (Except.ok a).bind b = b a := rfl
private theorem same {A B : Type _} {a : Check A} {l r : A → Check B}
    (h : ∀ x, l x = r x) : a.bind l = a.bind r := by rw [funext h]

theorem compile_append (f : Nat) (w : World) (h : Hooks w.rules w.types) (xs ys : List Job) :
    compileWith f w h (xs ++ ys) = (compileWith f w h xs).bind (resume h f ys) := by
  induction xs generalizing w with
  | nil =>
    change _ = resume h f ys ⟨w, .done w⟩
    change compileWith f w h ys = (compileWith f w h ys).bind (fun x => .ok x)
    cases compileWith f w h ys <;> rfl
  | cons j xs ih =>
    cases j <;> simp only [List.cons_append, compileWith, bind, pure, Except.pure]
    all_goals repeat' first | rfl | split | (rw [assoc]; apply same; intro x)
    all_goals erw [ih]
    all_goals simp only [resume, bind, pure, Except.pure, assoc, left]
    all_goals apply same; intro a; apply same; intro b; rfl

private theorem split_bind (fuel : Nat) (w : World) (h : Hooks w.rules w.types)
    (xs ys js : List Job) (e : xs ++ ys = js) (k : Out w js → Check α) :
    (compileWith fuel w h js).bind k =
      (compileWith fuel w h xs).bind fun a =>
        (compileWith fuel a.1 (h.forward a.2.extension) ys).bind fun b =>
          k (e ▸ (⟨b.1, joinCode a.2 b.2⟩ : Out w _)) := by
  subst js; rw [compile_append]; simp only [resume, bind, pure, Except.pure, assoc, left]

variable {w u v : World}

private theorem paste_ok (n : Nat) (js : List Job) (a : Code w (js.take n) v) (b : Code v (js.drop n) u) :
    paste n js a b ≍ joinCode a b := by
  induction n generalizing w js with
  | zero => cases a; rfl
  | succ n ih =>
    cases js with
    | nil => cases a; rfl
    | cons j js =>
      cases a <;> simp only [paste, rehead, joinCode] <;> congr 1 <;>
        first | exact ih _ _ _ | exact (List.take_append_drop ..).symm

private theorem mk_eq {j k : List Job} (e : j = k)
    (a : Code w j v) (b : Code w k v) (eq : b ≍ a) :
    (⟨v,b⟩ : Out w k) = e ▸ (⟨v,a⟩ : Out w j) := by cases e; cases eq; rfl

theorem run_jobs (size fuel n : Nat) (w : World) (h : Hooks w.rules w.types)
    (js : List Job) (k : Out w js → Steps α) :
    run (jobs size fuel n w h js k) = (compileWith fuel w h js).bind (fun a => run (k a)) := by
  induction n generalizing w js with
  | zero => rfl
  | succ n ih =>
    rw [split_bind fuel w h _ _ _ (List.take_append_drop size js)]
    simp only [jobs, run, ih]
    apply same; intro a; apply same; intro b
    exact congrArg (fun c => run (k c)) (mk_eq _ _ _ (paste_ok _ _ _ _))

variable (size : Nat) (t : Surface.Target) (reg : Registry) (w : World) (h : Hooks w.rules w.types)

theorem run_file (f : Surface.File) (ready : Ready reg f)
    (k : (Σ v, TypedFile t reg w f v) → Steps α) :
    run (file size t reg w h f ready k) =
      (elaborateFileWith t reg w h f ready).bind (fun a => run (k a)) := by
  unfold file; dsimp only
  split <;> try rfl
  split <;> try rfl
  rename_i name named fresh
  generalize hl : run _ = lhs
  unfold elaborateFileWith
  split
  · rename_i eq; cases eq.symm.trans named
  rename_i x eq
  cases Option.some.inj (eq.symm.trans named)
  split
  · rename_i _ eq; cases eq.symm.trans fresh
  rw [← hl]; clear hl
  dsimp only
  split <;> simp only [*, run_jobs, bind, assoc, left] <;> try rfl
  apply same; intro a; split <;> simp only [*] <;> rfl

theorem run_chain (n : Nat) (fs : List Surface.File) (k : Build t reg w fs → Check α) :
    run (chain size t reg w h n fs k) = (buildChain t reg w h n fs).bind k := by
  induction n generalizing reg w fs with
  | zero => cases fs <;> rfl
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      simp only [chain, buildChain]
      cases pick reg (f :: fs) <;> simp only [run, run_file, ih, bind, pure, Except.pure, assoc, left]

variable (r : Rules) (D : Core.TypeModel) (hooks : Hooks (some r) D) (fs : List Surface.File)
theorem run_after {prev} (imports : DevelopmentWith r D prev) :
    run (after size r D hooks fs imports) = linkAfter hooks imports fs := by
  unfold after; dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  erw [run_chain]
  rename_i nv yes _ _ eq
  simp only [linkAfter, buildWith, eq, bind, pure, Except.pure, assoc, left]
  erw [ite_eq_right nv, ite_eq_left yes]
  apply same; intro b; split <;> rfl

end Silmaril.Logic.Lem.Shallow.Checkpoint.Proofs
