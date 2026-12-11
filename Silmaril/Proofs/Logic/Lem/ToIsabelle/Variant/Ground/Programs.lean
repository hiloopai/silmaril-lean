module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Programs

/-! # Computation on both branches of the specialized Vine match -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Programs.Proofs
open Core Datatype.Indexed.Ground.Client
attribute [local irreducible] d Variant.Indexed.Example.d checked

variable {i : plan.header.Index} (c : grp.Tag i)
  {n m : Nat} {Γ : scopes n} {Δ : scopes m} {a b : types}
  (ρ : @Env _ _ tw.types Fin.elim0 Γ.dst) (σ : @Env _ _ tw.types Fin.elim0 Δ.dst)

private theorem inject_eval {s : String} (pub : named c s) (eq : arg c = a) (x : code Γ a) :
    run tw.runtime (inject c pub eq x).dst ρ =
      (regular R i c).build Fin.elim0 (fun j => run tw.runtime
        (Variant.Indexed.Example.Vine.one (unary i c) (fun j => code Γ (field same S R i c j)) (cast (congrArg (code Γ) eq.symm) x) j).dst ρ) :=
  make_eval (Regular.imports d R) _ _ _

private theorem hit_eval {s : String} (pub : named c s) (eq : arg c = a) (x : code Δ a)
    (u : code Γ (object same S R i)) (yes : code Γ (a.arr b)) (no : code Γ b)
    (sameValue : run tw.runtime u.dst ρ = run tw.runtime (inject c pub eq x).dst σ) :
    run tw.runtime (inspect c eq u yes no).dst ρ = run tw.runtime yes.dst ρ (run tw.runtime x.dst σ) := by
  subst a
  unfold inspect caseField
  erw [case_eval, sameValue, inject_eval, tag_build, decide_eq_true rfl, ite_eq_left rfl, Datatype.Adapter.Focus.project_build]
  erw [Variant.Indexed.Example.Vine.at_one]; rfl

private theorem miss_eval (e : grp.Tag i) (ne : e ≠ c) {s : String} (pub : named e s)
    {z : types} (argE : arg e = z) (x : code Δ z) (eq : arg c = a)
    (u : code Γ (object same S R i)) (yes : code Γ (a.arr b)) (no : code Γ b)
    (sameValue : run tw.runtime u.dst ρ = run tw.runtime (inject e pub argE x).dst σ) :
    run tw.runtime (inspect c eq u yes no).dst ρ = run tw.runtime no.dst ρ := by
  unfold inspect caseField
  erw [case_eval, sameValue, inject_eval, tag_build, decide_eq_false ne]; rfl

private theorem pair (x : code Γ a) (y : code Γ b) :
    run tw.runtime (Program.pair lib reg x y).dst ρ = (run tw.runtime x.dst ρ, run tw.runtime y.dst ρ) := by
  simp only [Program.pair, run, Term.eval, Pattern.Includes.eval, Data.eval_pair]; rfl

private theorem snd (x : code Γ (a.prod b)) :
    run tw.runtime (Program.snd lib reg x).dst ρ = (run tw.runtime x.dst ρ).2 := by
  simp only [Program.snd, run, Term.eval, Pattern.Includes.eval, Data.eval_snd]

private theorem lam (x : code (Γ.push a) b) (v : Value tw.types a.dst) :
    run tw.runtime x.lam.dst ρ v = run tw.runtime x.dst (@Env.push _ _ tw.types _ _ _ ρ v) := rfl

theorem read_bud (x : code Γ .bool) :
    run tw.runtime (read (bud x)).dst ρ = run tw.runtime x.dst ρ := by
  unfold read bud
  erw [hit_eval rise ρ ρ _ _ _ _ _ _ rfl, lam]
  refine (hit_eval load _ ρ names.2.2.1 loadType (Program.pair lib reg (.bool true) x) _ _ _ ?_).trans ?_
  · erw [snd, pair]; rfl
  · erw [lam, snd, pair]

theorem read_back (flag : code Γ .bool) (xs : code Γ vine.list) :
    run tw.runtime (read (fallen flag xs)).dst ρ = false := by
  unfold read fallen
  erw [hit_eval rise ρ ρ _ _ _ _ _ _ rfl, lam]
  refine (miss_eval load _ ρ ret (by decide +kernel) names.2.2.2 backType xs loadType _ _ _ ?_).trans rfl
  erw [snd, pair]; rfl

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Programs.Proofs
