module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Literals
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reconstruction

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Proofs
open Core Source Standard.VerifiedTargets
variable {t ss} {d : Standard.Linked t ss} {a : Ty 0}

private abbrev run (v : Expr d a) :=
  @Term.value _ (scalarTypes d) _ _ (d.development.world.runtimeAt (scalarEq d)) v Fin.elim0

private theorem scalar {o} (e : ScalarMethod d o) {m : Nat} {Γ : Ctx 0 m}
    (ρ : @Env _ _ (scalarTypes d) Fin.elim0 Γ) :
    letI := scalarTypes d
    (Indreln.Binders.global e.sym).eval (d.development.world.runtimeAt (scalarEq d)) Fin.elim0 ρ =
      o.meaning d.prepared.types Fin.elim0 := by
  let _ := scalarTypes d
  obtain ⟨_,c,h,val⟩ := Agreement.scalar d o e.job
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (e.found.symm.trans h))).2
  let M := d.development.world.runtimeAt (scalarEq d)
  have hr := (Ref.mk o.scheme e.sym Ty.param).eval_term o.ty.subst_id M Fin.elim0 ρ
  have hh (δ : TyEnv 0) : HEq (M o.scheme e.sym δ) (o.meaning d.prepared.types Fin.elim0) := by
    cases (show δ = Fin.elim0 from Subsingleton.elim _ _)
    exact heq_of_eq (val _)
  exact eq_of_heq (hr.trans (hh _))

private theorem select (v : Expr d a) : run (d := d) (selectOne d v) = run (d := d) v := by
  let _ := scalarTypes d
  have hw : d.development.world.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  exact Classes.Dictionary.project_pack _ Fin.elim0 (fun i => i.elim0) _
    (data (scalarEq d) hw) (fun _ : Fin 1 => v) 0

private theorem method {u v : Expr d a} (ok : (scalarMatch? d u v).isSome) :
    run (d := d) u = run (d := d) v := by
  let w := d.development.world
  let _ := w.types
  let keep := fun k => k == intOf.key || k == Scalar.External.intNegate.key
  have e := congrFun ((scalarMatch? d u v).get ok |>.down _ w.runtime) Fin.elim0
  have h := unfold_eval d.development.files.extension (Development.adaptedModel d.development).property
    keep u Fin.elim0 (fun i => i.elim0)
  exact eq_of_heq ((Source.value_heq (scalarEq d) rfl u).trans
    ((heq_of_eq (h.symm.trans e)).trans (Source.value_heq rfl (scalarEq d) v)))

variable (m : Methods d)

private theorem positive : run (d := d) m.pos = Int.ofNat := by
  rw [method m.positive,Source.convert,select]
  funext k
  simp only [run,Term.value,Term.eval]
  erw [scalar m.conv]; rfl

private theorem negative : run (d := d) m.neg = Int.neg := by
  rw [method m.negative,negate,select]
  exact scalar m.minus (fun i => i.elim0)

private theorem lit (k : Nat) : run (d := d) (m.literal k) = Int.ofNat k := by
  exact (Library.Adapter.eval_applyNumeral _ _ _ _ _).trans (congrFun (positive m) k)

public theorem literal (k : Nat) : eval d (m.literal k) = Int.ofNat k :=
  (eq_of_heq (Source.value_heq (Source.types d) (scalarEq d) _)).trans (lit m k)

public theorem input (c : Claim) : eval d (m.input c) = c.n := by
  cases c
  · refine (eq_of_heq (Source.value_heq (Source.types d) (scalarEq d) _)).trans ?_
    change run (d := d) m.neg (run (d := d) (m.literal 11)) = _
    rw [negative,lit]; rfl
  · exact literal m 8

private theorem beta (u : Expr d a) : eval d (Directives.Linker.beta u) = eval d u :=
  letI := D d
  Directives.Linker.eval_beta _ Fin.elim0 _ _

public theorem right {c q} (s : Shape d c q)
    (n : s.args.lhs = m.input c) (b : s.args.rhs = m.literal 4) (r : s.Right m) :
    eval d (.letIn s.bind.seed s.expr.rhs) = c.rhs c.input := by
  rw [← beta]; change eval d s.right = _
  cases c
  · rw [r, beta]
    exact seed_of s (by rw [n,input]) (by rw [b,literal]; rfl)
  · obtain ⟨f,form,ok⟩ := r
    rw [form]; change eval d f (eval d (m.literal 2)) = _
    rw [compare ok,literal]
    exact congrFun (symbol s.supported s.L .fromInt (Γ := Fin.elim0) (fun i => i.elim0)) (2 : Int)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Proofs
