module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Values

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
open Core Standard.VerifiedTargets
variable {t ss key a} {d : Standard.Linked t ss} {q : Shallow.NamedClaim d.development key}

private theorem changeTypes {w : Elaboration.World} {A B : TypeModel}
    (e : w.types = A) (f : w.types = B) (u : Closed w.frag a) :
    HEq (@Term.value _ A _ _ (w.runtimeAt e) u Fin.elim0)
      (@Term.value _ B _ _ (w.runtimeAt f) u Fin.elim0) := by cases e; cases f; rfl

public theorem expand_eq (keep : Selection) (u : Closed d.development.world.frag a) :
    source d (unfoldTerm d.development.files.extension keep u) = source d u := by
  let _ := d.development.world.types
  have h := unfold_eval d.development.files.extension
    (Development.adaptedModel d.development).property keep u Fin.elim0 (fun i => i.elim0)
  exact eq_of_heq ((changeTypes (types d) rfl _).trans ((heq_of_eq h).trans (changeTypes rfl (types d) u)))

private theorem operands (e : Source.Equality d q a) :
    q.Holds ↔ source d e.args.lhs = source d e.args.rhs := by
  have x := changeTypes (Source.types d) (types d) e.args.lhs
  have y := changeTypes (Source.types d) (types d) e.args.rhs
  exact (Source.Equality.iff e).trans ⟨fun h => eq_of_heq ((x.symm.trans (heq_of_eq h)).trans y),
    fun h => eq_of_heq ((x.trans (heq_of_eq h)).trans y.symm)⟩

public theorem real_eq (e : Source.Equality d q R) {x y : Rat}
    (l : HEq (source d e.args.lhs) (x : ℝ)) (r : HEq (source d e.args.rhs) (y : ℝ)) :
    q.claim.run = (Predicate.eqRat x y).run := by
  have h := operands e
  rw [eq_of_heq l, eq_of_heq r] at h
  exact Bool.eq_iff_iff.mpr (h.trans ((Rat.cast_inj (α := ℝ)).trans decide_eq_true_iff.symm))

public theorem int_eq (e : Source.Equality d q Z) {x y : Int}
    (l : HEq (source d e.args.lhs) x) (r : HEq (source d e.args.rhs) y) :
    q.claim.run = (Predicate.eqInt x y).run := by
  have h := operands e
  rw [eq_of_heq l, eq_of_heq r] at h
  exact Bool.eq_iff_iff.mpr (h.trans (@decide_eq_true_iff (x = y) inferInstance).symm)

public theorem source_pred {n} {v : Arithmetic.prop d}
    (h : Directives.Linker.beta q.claim.term = Arithmetic.sourceNeg (d := d) n v)
    {p : Predicate} (c : source d v = p.run) :
    q.claim.run = (if n then Predicate.not p else p).run := by
  let _ := D d.prepared.types
  have e : q.claim.run = source d q.claim.term := eq_of_heq (changeTypes rfl (types d) _)
  have b := Directives.Linker.eval_beta (d.development.world.runtimeAt (types d))
    Fin.elim0 (fun i => i.elim0) q.claim.term
  rw [h] at b
  have f := e.trans b.symm
  cases n
  · exact f.trans c
  have g := Term.eval_map d.development.world.data (d.development.world.runtimeAt (types d))
    Fin.elim0 (Data.cond (Γ := Fin.elim0) .bool) (fun i => i.elim0)
  rw [data_eq (types d) (by rw [d.development.files.extension.rules_eq]; rfl)] at g
  change source d (Arithmetic.cond d) = _ at g
  change q.claim.run = source d (Arithmetic.cond d) (source d v) false true at f
  rw [g, c] at f
  change q.claim.run = !p.run
  cases x : p.run <;> rw [x] at f <;> exact f

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
