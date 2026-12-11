module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reconstruction
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Source
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Native
import Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Proofs

open Core Standard.VerifiedTargets Source
open scoped Shallow

variable {t ss} {d : Standard.Linked t ss} (on : t = .hol ∨ t = .isabelle) (L : Entries d)
  {m : Nat} {Γ : Ctx 0 m}

include on in
private theorem lookup (p : Primitive) : d.prepared.numbers.lookup (op d p).key = some (op d p) := by
  rcases on with rfl | rfl <;> cases p <;> lem_rfl

include on in
theorem symbol (p : Primitive) (ρ : @Env _ _ (D d) Fin.elim0 Γ) :
    letI := D d
    (use L p).eval (d.development.world.runtimeAt (Source.types d)) Fin.elim0 ρ = (op d p).value := by
  let _ := D d
  let M := d.development.world.runtimeAt (Source.types d)
  have h := Agreement.installed d (L p).job (lookup on p)
  obtain ⟨_, c, hc, hv⟩ := h
  have e := Option.some.inj ((L p).lookup.symm.trans hc)
  cases eq_of_heq (Sigma.mk.inj e).2
  have hr := (Ref.mk (op d p).scheme (L p).sym Ty.param).eval_term (op d p).ty.subst_id M Fin.elim0 ρ
  have rh (δ) : HEq ((op d p).run δ) (op d p).value := by
    unfold Op.run atEnv; exact cast_heq _ _
  exact eq_of_heq (hr.trans ((heq_of_eq (hv _)).trans (rh _)))

theorem data {w : Elaboration.World} {T} (h : w.types = T) (hw : w.rules.isSome) :
    @Model.reduct T _ _ w.data (w.runtimeAt h) = @Data.model T := by
  cases h; exact w.dataLaw hw

include on in
private theorem division (ρ : @Env _ _ (D d) Fin.elim0 Γ) :
    letI := D d
    (Source.division L).eval (d.development.world.runtimeAt (Source.types d)) Fin.elim0 ρ = divide t := by
  let _ := D d
  have hw : d.development.world.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  exact (Classes.Dictionary.project_pack _ Fin.elim0 ρ _ (data (Source.types d) hw)
    (fun _ : Fin 1 => use L .div) 0).trans (symbol on L .div ρ)

private theorem transfer {w : Elaboration.World} {T} (hd : w.types = T) {a} (u v : Closed w.frag a)
    (e : @Term.value _ w.types _ _ w.runtime u Fin.elim0 = @Term.value _ w.types _ _ w.runtime v Fin.elim0) :
    @Term.value _ T _ _ (w.runtimeAt hd) u Fin.elim0 = @Term.value _ T _ _ (w.runtimeAt hd) v Fin.elim0 := by
  cases hd; exact e

theorem compare {a} {u v : Closed d.development.world.frag a}
    (h : (compare? (d := d) u v).isSome) : eval d u = eval d v := by
  have e := congrFun ((compare? (d := d) u v).get h |>.down _ d.development.world.runtime) Fin.elim0
  have oe := unfold_eval d.development.files.extension (Development.adaptedModel d.development).property
    retain u Fin.elim0 (fun i => i.elim0)
  exact transfer (Source.types d) u v (oe.symm.trans e)

include on in
theorem fraction : eval d (Source.fraction L) =
    fun n b : Int => divide t (Rat.ofInt n) (Rat.ofInt b) := by
  let _ := D d
  funext n b
  simp only [Source.eval, Source.fraction, Term.value, Term.eval, division on]
  erw [symbol on L .fromInt]
  rfl

include on in
theorem reconstruct : eval d (Source.reconstruct L) = (id : Rat → Rat) := by
  let _ := D d
  funext r
  simp only [Source.eval, Source.reconstruct, Term.value, Term.eval, division on]
  erw [symbol on L .fromInteger, symbol on L .num, symbol on L .den]
  change divide t (Rat.ofInt r.num) (Rat.ofInt (.ofNat r.den)) = r
  rcases on with rfl | rfl
  · exact Rational.reconstruct Standard.holNumbers (0 : Rat) _
  · exact Rational.reconstruct .isabelle () _

variable {c : Claim} {q : Shallow.NamedClaim d.development c.key} (s : Reconstruction d c q)

theorem constructor_eq : eval d s.args.op = fun n b : Int => divide t (Rat.ofInt n) (Rat.ofInt b) :=
  (compare s.fracCheck).trans (fraction s.supported s.L)

theorem projection_eq : eval d (.lam s.expr.lhs) = (id : Rat → Rat) :=
  (compare s.lhsCheck).trans (reconstruct s.supported s.L)

theorem seed_of (w : Shape d c q) (n : eval d w.args.lhs = c.n) (b : eval d w.args.rhs = (4 : Int)) :
    eval d w.bind.seed = c.input := by
  have e : eval d w.bind.seed = eval d w.args.op (eval d w.args.lhs) (eval d w.args.rhs) :=
    congrArg (eval d) w.args.form
  rw [e, compare w.fracCheck, fraction w.supported w.L, n, b]
  rcases w.supported with rfl | rfl
  · change Rational.divide Standard.holNumbers (0 : Rat) (Rat.ofInt c.n) (Rat.ofInt 4) = _
    rw [Rational.divide_nonzero Standard.holNumbers (0 : Rat) (Rat.ofInt c.n) _ (show Rat.ofInt 4 ≠ 0 by decide)]
    exact (Rat.divInt_eq_div _ _).symm
  · exact Rational.isabelle_fraction c.n 4

theorem seed : eval d s.bind.seed = c.input := seed_of s.toShape s.numerator s.denominator

include s in
theorem holds : q.Holds := by
  let _ := d.development.world.types
  let w := d.development.world
  let f := Term.letIn s.bind.seed s.expr.op
  let x := Term.letIn s.bind.seed s.expr.lhs
  let y := Term.letIn s.bind.seed s.expr.rhs
  have form := s.bind.form.trans (congrArg (Term.letIn s.bind.seed) s.expr.form)
  have h : q.claim.run = (f.app x |>.app y).value w.runtime Fin.elim0 :=
    (congrArg (fun u : Elaboration.ClosedBool _ => u.value w.runtime Fin.elim0) form).trans rfl
  rw [Shallow.NamedClaim.Holds, h]
  apply (matched_eq Q s.equality f s.eqCheck x y).mpr
  change eval d (.lam s.expr.lhs) (eval d s.bind.seed) = eval d y
  exact ((congrFun (projection_eq s) _).trans (seed s)).trans ((s.rhs.trans (rhs c)).symm)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Proofs
