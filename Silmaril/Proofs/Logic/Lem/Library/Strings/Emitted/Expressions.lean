module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Expressions

public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted.Proofs
open Core Elaboration
open Numbers.Emitted (Closed)
open Standard.VerifiedTargets (unfold_eval)
variable {w : World} {base : TypeModel} {b : Source.Inputs w base}

private theorem castBool {T} (e : w.types = T) (v : Closed w.frag .bool) :
    @Term.value _ T _ _ (w.runtimeAt e) v Fin.elim0 =
      @Term.value _ w.types _ _ w.runtime v Fin.elim0 := by
  cases e; rfl

theorem run (s : Source.Inputs w base) (c : Claim w) :
    Source.value s (Source.normal s c.term) = c.run :=
  (castBool s.types _).trans ((Source.stage_eq s _).trans ((Source.stage_eq s _).trans (Source.stage_eq s _)))

private theorem choose (u x y : Closed w.frag .bool) :
    Source.value b (Source.choose b u x y) =
      if (show Bool from Source.value b u) then Source.value b x else Source.value b y := by
  let _ := Scalar.types base
  have e := b.kit.data.eval Fin.elim0 (Data.cond (Γ := Fin.elim0) .bool) (fun i => i.elim0)
  exact congrFun (congrFun (congrFun e (Source.value b u)) (Source.value b x)) (Source.value b y)

theorem empty (isa : Bool) : eval (emptyCase isa) = Source.value b (Source.emptyCase b) := by
  have h := (b.kit.empty_test Fin.elim0 (fun i => i.elim0) b.kit.empty).mpr rfl
  change Source.value b (b.kit.isEmpty b.kit.empty) = true at h
  unfold Source.emptyCase; dsimp only
  erw [choose, choose (b.kit.isEmpty b.kit.empty), h]
  cases isa <;> rfl

private theorem wrapping (n : Bool) {u v} (h : eval u = Source.value b v) :
    eval (negated n u) = Source.value b (Source.negated b n v) := by
  cases n
  · exact h
  · change Bool.not (eval u) = Source.value b (Source.choose b v (.bool false) (.bool true))
    rw [choose, ← h]
    let x : Bool := eval u
    change (!x) = if x then false else true
    cases x <;> rfl

private theorem eq_native (k : Kind) :
    eval (equal k) = fun (x y : k.carrier) => decide (x = y) := by cases k <;> rfl

theorem compared {v u} (c : Compared b v u) : eval u = Source.value b v := by
  refine (congrArg (@eval .bool) c.wrap).trans (Eq.trans ?_ (congrArg (Source.value b) c.split).symm)
  apply wrapping
  let k := c.sort
  let x : k.carrier := eval c.dst.lhs
  let y : k.carrier := eval c.dst.rhs
  have h : Source.value b c.src.op (Source.value b c.src.lhs) (Source.value b c.src.rhs) = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    erw [decide_eq_true_iff, c.method, ← Source.eval_eq b c.src.lhs, ← Source.eval_eq b c.src.rhs]
    erw [← (k.view base).injective.eq_iff, c.left, c.right]
  have dst := congrArg (@eval .bool) c.dst.form
  change eval c.target = eval c.dst.op x y at dst
  erw [c.relation,eq_native c.sort] at dst
  exact dst.trans (h.symm.trans (congrArg (Source.value b) c.src.form).symm)

end Silmaril.Logic.Lem.Library.Strings.Emitted.Proofs
