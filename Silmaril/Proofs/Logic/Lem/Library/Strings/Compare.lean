module

public import Silmaril.Logic.Lem.Library.Strings.Compare.Defs
import all Silmaril.Logic.Lem.Library.Strings.Compare.Defs
import Silmaril.Logic.Lem.Inference.Thms

/-! # Recovering the implicit EQ reference in the compiled comparison -/

namespace Silmaril.Logic.Lem.Library.Strings.Compare.Proofs
open Core Shallow
set_option maxRecDepth 40000
attribute [local irreducible] linked symbol equal

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

-- Replay the constructor in the world of the original inline job.
private def base := lem_files% ["basic_classes.lem" => "type ordering = LT | EQ | GT"]
private def before := base.start (linked t on).prepared (by rcases on with rfl | rfl <;> lem_rfl)
private def eqRef := (value? (before t on).development ["Basic_classes", "EQ"] ordScheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

private def program {F : Fragment} (c : F.Const ordScheme) : Inference.Expr F 0 :=
  .lam (.lam (.global c))
private def check? {F : Fragment} (c : F.Const ordScheme) (a : Ty 0) :=
  Inference.check Fin.elim0 (program c) (res a)
private theorem hd : (before t on).development.world.types = D t on :=
  (before t on).development.files.extension.types_eq
attribute [local irreducible] before eqRef result
private theorem present {F : Fragment} (c : F.Const ordScheme) : (check? c orderTy).isSome := by lem_rfl
private def actual := (check? (eqRef t on).symbol (result t on)).get
  (by rw [result_eq]; exact present _)
private noncomputable def modelBefore : @Model (D t on) (before t on).development.world.frag :=
  (before t on).development.world.runtimeAt (hd t on)
private noncomputable def interpreted (δ : TyEnv 0) :=
  @Term.value _ (D t on) _ _ (modelBefore t on) (actual t on) δ

private theorem read_cmp (δ : TyEnv 0) : (symbol t on).apply δ = interpreted t on δ := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem eq_before (δ : TyEnv 0) : modelBefore t on ordScheme (eqRef t on).symbol δ = (equal t on).apply δ := by
  rcases on with rfl | rfl <;> lem_rfl

-- The two lambdas constrain an implicit instance of a nominal type.
-- Uniqueness of the successful check recovers the entire intrinsic term,
-- including the result transport.
private theorem checked {F : Fragment} (c : F.Const ordScheme) {a : Ty 0} (eq : orderTy = a)
    (h : (check? c a).isSome) : (check? c a).get h = constant c eq := by
  apply Option.some.inj
  rw [Option.some_get]
  apply (Inference.check_eq_some_iff _).mpr
  refine ⟨?_, ((Inference.check_isSome_iff ..).mp h).2⟩
  exact congrArg (fun b : Core.Linked F 0 2 => (Inference.forget b).lam.lam)
    ((Ref.mk ordScheme c Ty.param).erase_term (Γ := (Ctx.push Fin.elim0 Scalar.string).push Scalar.string)
      (orderTy.subst_id.trans eq))

private theorem constant_eq {I : TypeModel} {F : Fragment} (M : Model F) (c : F.Const ordScheme)
    {a : Ty 0} (eq : orderTy = a) (δ : TyEnv 0) (x y : Val δ Scalar.string) :
    (constant c eq).value M δ x y = cast (congrArg (Val δ) eq) (M ordScheme c δ) := by
  cases eq
  exact eq_of_heq ((Ref.mk ordScheme c Ty.param).eval_term orderTy.subst_id M δ _)

public theorem compare_eq (x y : Str t on) :
    (symbol t on).apply Fin.elim0 x y =
      cast (congrArg (@Val 0 (D t on) Fin.elim0) (result_eq t on).symm) ((equal t on).apply Fin.elim0) := by
  rw [read_cmp, interpreted, actual, checked _ (result_eq t on).symm, constant_eq, eq_before]

public theorem both :
    letI := D t on
    ∀ δ xs, (comparator t on).eval (model t on).terms δ xs = (tie t on).eval (model t on).terms δ xs := by
  intro δ xs
  cases show δ = Fin.elim0 from funext fun i => i.elim0
  cases show xs = (fun i => i.elim0) from funext fun i => i.elim0
  let _ := D t on
  have lhs : (comparator t on).value (model t on).terms Fin.elim0 = (symbol t on).apply Fin.elim0 :=
    eq_of_heq ((Ref.mk (cmpScheme t on) (symbol t on).symbol Ty.param).eval_term
      (cmpScheme t on).body.subst_id (model t on).terms Fin.elim0 _)
  change (comparator t on).value _ _ = (tie t on).value _ _
  refine lhs.trans ?_
  funext x y
  exact (compare_eq t on x y).trans
    (constant_eq (model t on).terms (equal t on).symbol (result_eq t on).symm Fin.elim0 x y).symm

end Silmaril.Logic.Lem.Library.Strings.Compare.Proofs
