module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Square.Defs

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Square.Proofs
open Core Recursion Standard.VerifiedTargets
variable {t ss} (d : Standard.Linked t ss) {a : Ty 0}

private theorem convert {w : Elaboration.World} {D a} (h : w.types = D)
    {x y : Closed w.frag a}
    (e : @Term.value _ w.types _ _ w.runtime x Fin.elim0 = @Term.value _ w.types _ _ w.runtime y Fin.elim0) :
    @Term.value _ D _ _ (w.runtimeAt h) x Fin.elim0 = @Term.value _ D _ _ (w.runtimeAt h) y Fin.elim0 := by
  cases h; exact e

private theorem same {w : Elaboration.World} {D} (h : w.types = D) (u : Closed w.frag .bool) :
    @Term.value _ w.types _ _ w.runtime u Fin.elim0 = @Term.value _ D _ _ (w.runtimeAt h) u Fin.elim0 := by
  cases h; rfl

public theorem equality {u} (c : Source.EqualAt d u .nat) :
    Source.eval d u = @decide _ ((inferInstance : DecidableEq Nat) (Source.eval d c.args.lhs) (Source.eval d c.args.rhs)) :=
  (same (Source.types d) _).symm.trans (Bool.eq_iff_iff.mpr (c.iff.trans (@decide_eq_true_iff _ ((inferInstance : DecidableEq Nat) _ _)).symm))

private theorem beta (u : Expr d a) : Source.eval d (Directives.Linker.beta u) = Source.eval d u :=
  letI := Source.D d
  Directives.Linker.eval_beta (d.development.world.runtimeAt (Source.types d)) Fin.elim0 (fun i => i.elim0) u

private theorem field_eq (f : Expr d (power a)) : Source.eval d (field d f) = Source.eval d f := by
  let _ := d.development.world.types
  let ext := d.development.files.extension
  have on : d.development.world.rules.isSome := by rw [ext.rules_eq]; rfl
  have h := (Ranked.projections d.development.world on 8 (unfoldTerm ext retain f)).property
  exact convert (Source.types d) (h.trans (unfold_eval ext (Development.adaptedModel d.development).property
    retain f Fin.elim0 (fun i => i.elim0)))

public theorem expand_eq (u : Expr d a) : Source.eval d (expand d u) = Source.eval d u := by
  unfold expand
  split
  · rename_i b f x n
    by_cases h : b = a
    · subst b
      erw [dite_eq_left (show a = a from rfl)]
      erw [beta]
      exact congrArg (fun g : V d (power a) => g (Source.eval d x) (Source.eval d n)) (field_eq d f)
    · erw [dite_eq_right h]
  · rfl

private theorem data {w : Elaboration.World} {D} (e : w.types = D) (on : w.rules.isSome) :
    @Model.reduct D _ _ w.data (w.runtimeAt e) = @Data.model D := by
  cases e; exact w.dataLaw on

private theorem liftData (x : Closed Data.fragment a) :
    Source.eval d (x.map d.development.world.data) =
      @Term.value _ (Source.D d) _ _ (@Data.model (Source.D d)) x Fin.elim0 := by
  let _ := Source.D d
  have on : d.development.world.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  unfold Source.eval Term.value
  rw [Term.eval_map, data (Source.types d) on]

public theorem branch {u : Expr d a} (b : Branch d u) :
    Source.eval d u = if (show Bool from Source.eval d b.cond) then Source.eval d b.yes else Source.eval d b.no := by
  have e := congrArg (Source.eval d) b.form
  change Source.eval d u = Source.eval d ((Data.cond a).map _) _ _ _ at e
  rw [liftData] at e
  exact e

public theorem guard_eq (p : Aux d) (a : Ty 0) (n : Nat) :
    Source.eval d (guardAt d p a n) = Source.eval d (guardFn d p a) n := by
  rw [guardAt, beta]
  exact congrArg (Source.eval d (guardFn d p a)) (liftData d (Data.numeral n))

private theorem atTypes {w : Elaboration.World} {D} (hd : w.types = D)
    (p : NatMatch.Installed w key .square) (δ : TyEnv 1) :
    letI := D
    w.runtimeAt hd _ p.sym δ = p.program.value (w.runtimeAt hd) δ := by
  cases hd; exact p.equation δ

public theorem aux (p : Aux d) (a : Ty 0) :
    Source.eval d (term d p a) = @NatMatch.square (V d a) (Source.eval d (guardFn d p a)) := by
  let _ := Source.D d
  let M := d.development.world.runtimeAt (Source.types d)
  let δ : TyEnv 1 := fun i => (inst a i).denote Fin.elim0
  have testEq : Source.eval d (guardFn d p a) = NatMatch.predicate M δ (test d p) :=
    eq_of_heq (Directives.Inline.eval_instantiate M Fin.elim0 (inst a)
      (Term.lam (test d p)) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0))
  have value : Source.eval d (term d p a) = M _ p.sym δ :=
    eq_of_heq ((ref d p a).eval_term rfl M Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0))
  rw [value, testEq]
  have h := atTypes (Source.types d) p δ
  have form : p.program = .square (test d p) := by unfold test; cases p.program; rfl
  rw [form] at h
  exact h

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Square.Proofs
