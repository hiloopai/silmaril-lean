module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Source

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Proofs

open Core Source Standard.VerifiedTargets
open HOL4.FromLem.Basic.Lowering.Comparator (candidate method scheme)
open Classes.Dictionary

variable {w : Elaboration.World} (a : Ty 0)

private theorem eq_rule (e : Source.Structural w) (hw : w.rules.isSome) :
    letI := w.types
    ∀ x y, (candidate a w e.val false true).value w.runtime Fin.elim0 x y = true ↔ x = y := by
  let _ := w.types
  have h : (candidate a w e.val false true).value w.runtime Fin.elim0 =
      (method a w e.val false).value w.runtime Fin.elim0 :=
    project_pack w.runtime Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0) w.data (w.dataLaw hw)
      (ts := fun _ : Fin 2 => (scheme a).body) (fun i => method a w e.val (i == 1)) 0
  rw [h]
  exact fun x y => HOL4.FromLem.Basic.structural_true e.property.1 e.property.2 Fin.elim0 (fun i => i.elim0) x y

private theorem transport {D} (hd : w.types = D) (x y : Closed w.frag a) :
    @Term.value _ w.types _ _ w.runtime x Fin.elim0 = @Term.value _ w.types _ _ w.runtime y Fin.elim0 ↔
    @Term.value _ D _ _ (w.runtimeAt hd) x Fin.elim0 = @Term.value _ D _ _ (w.runtimeAt hd) y Fin.elim0 := by
  cases hd; rfl

theorem matched_eq {t ss} {d : Standard.Linked t ss} (e : Source.Structural d.development.world)
    (u : Closed d.development.world.frag (a.arr (a.arr .bool)))
    (hit : (matchEq? d e a u).isSome) (x y : Closed d.development.world.frag a) :
    letI := d.development.world.types
    (u.app x |>.app y).value d.development.world.runtime Fin.elim0 = true ↔ eval d x = eval d y := by
  let w := d.development.world
  let _ := w.types
  have h := congrFun ((matchEq? d e a u).get hit |>.down w.types w.runtime) Fin.elim0
  have oe := unfold_eval d.development.files.extension (Development.adaptedModel d.development).property
    primitivesOnly u Fin.elim0 (fun i => i.elim0)
  have op : u.value w.runtime Fin.elim0 = (candidate a w e.val false true).value w.runtime Fin.elim0 :=
    (oe.symm.trans h).trans (unfold_eval _ (Development.adaptedModel d.development).property
      primitivesOnly _ Fin.elim0 (fun i => i.elim0))
  change u.value w.runtime Fin.elim0 (x.value w.runtime Fin.elim0) (y.value w.runtime Fin.elim0) = true ↔ _
  rw [op]
  exact (eq_rule a e (by rw [d.development.files.extension.rules_eq]; rfl) _ _).trans
    (transport a (Source.types d) _ _)

theorem equalAt {t ss} {d : Standard.Linked t ss} {v a} (s : EqualAt d v a) :
    @Term.value _ d.development.world.types _ _ d.development.world.runtime v Fin.elim0 = true ↔
      eval d s.args.lhs = eval d s.args.rhs := by
  have h := congrArg (fun u => @Term.value _ d.development.world.types _ _ d.development.world.runtime u Fin.elim0) s.args.form
  exact (iff_of_eq (congrArg (· = true) h)).trans (matched_eq a s.equality _ s.matched _ _)

theorem equality {t ss k} {d : Standard.Linked t ss} {q : Shallow.NamedClaim d.development k}
    {a} (s : Equality d q a) : q.Holds ↔ eval d s.args.lhs = eval d s.args.rhs := by
  let w := d.development.world
  let _ := w.types
  have lhs := (Directives.Linker.eval_beta w.runtime Fin.elim0 (fun i => i.elim0) q.claim.term).symm
  exact (iff_of_eq (congrArg (· = true) lhs)).trans (equalAt s)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Proofs
