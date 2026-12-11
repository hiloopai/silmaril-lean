module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Defs

public section
namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator

open Silmaril.Logic Lem HOL4 HOL4.FromLem HOL4.FromLem.Basic
open HOL4.FromLem.Basic.Lowering.Comparator
open Lem.Library.Basic (Op)
open Lem.Standard.VerifiedTargets

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {n : Nat} {a : Core.Ty n} {key : Elaboration.Key} {name : QName} {neg : Bool}
  (u : Checked d a key name neg)

theorem definition_eq {T : Core.TypeModel} {M : @Core.Model T d.development.world.frag}
    {P : Development.InstallPolicy} {C : Development.Contract _}
    (adm : Core.Interpretation.mk T M ∈ (Development.follow P d.development.files.extension C).admitted)
    (δ : Core.TyEnv n) :
    M _ u.exported.symbol δ = (candidate a d.development.world u.eq neg u.dict).value M δ := by
  let _ := T
  let b := d.development
  let e := b.files.extension
  let f : Elaboration.Body b.world.frag (scheme a) := Indreln.Binders.global u.exported.symbol
  let g := candidate a b.world u.eq neg u.dict
  have eq := congrFun (u.agrees T M) δ
  have hg : f.value M δ = g.value M δ :=
    (unfold_eval e adm primitivesOnly f δ _).symm.trans (eq.trans (unfold_eval e adm primitivesOnly g δ _))
  exact (eq_of_heq ((Core.Ref.mk _ u.exported.symbol Core.Ty.param).eval_term
    (scheme a).body.subst_id M δ (Γ := Fin.elim0) _)).symm.trans hg

private theorem projected (w : Elaboration.World) (c : w.frag.Const Op.structural.scheme)
    (data : @Core.Model.reduct w.types _ _ w.data w.runtime = @Core.Data.model w.types) (δ : Core.TyEnv n) (dict : Bool) :
    letI := w.types
    (candidate a w c neg dict).value w.runtime δ = (method a w c neg).value w.runtime δ := by
  let _ := w.types
  cases dict
  · rfl
  · have h := Classes.Dictionary.project_pack w.runtime δ (Γ := Fin.elim0) (fun i => i.elim0)
      w.data data (ts := fun _ : Fin 2 => (scheme a).body) (fun i => method a w c (i == 1)) (if neg then 1 else 0)
    cases neg <;> exact h

theorem law (δ : Core.TyEnv n) (x y : @Core.Val _ d.development.world.types δ a) :
    d.development.world.runtime _ u.exported.symbol δ x y = true ↔ if neg then x ≠ y else x = y := by
  let b := d.development
  let w := b.world
  let _ := w.types
  have data := w.dataLaw (by rw [b.files.extension.rules_eq]; rfl)
  have body := (definition_eq u (Development.adaptedModel b).property δ).trans (projected w u.eq data δ u.dict)
  rw [body]
  cases neg
  · exact structural_true u.realized u.found δ _ x y
  · let e : Bool := (Basic.structural (w := w.frame) u.eq a).value w.runtime δ x y
    have law : e = true ↔ x = y := structural_true u.realized u.found δ _ x y
    change ((Core.Data.cond .bool).map w.data).value w.runtime δ e false true = true ↔ x ≠ y
    simp only [Core.Term.value, Core.Term.eval_map, data]
    change (if e then false else true) = true ↔ x ≠ y
    simpa using Bool.eq_false_iff.trans law.not

variable {O : TypeOps} {S : Signature O} (L : Library O) (fresh : FreshName S)
  (covers : ∀ i, i ∈ (ty L (scheme a).body).vars)
  (M : Model S) (σ : Fin n → Ty O 0)
  (carrier : Value M.families ((ty L a).subst σ) = @Core.Val _ d.development.world.types (params M.families σ) a)

include carrier in
theorem meaning :
    HEq ((declaration a L fresh neg covers).meaning M σ) (u.exported.apply (params M.families σ)) := by
  let δ := params M.families σ
  refine HEq.trans ?_ (import_value u.exported δ)
  cases neg
  · exact (eqT_heq_iff (Δ := []) M _ (@HOL.emptyBoundEnv _ M.families.toHOL) carrier _).2 (law u δ)
  · exact (neT_heq_iff (Δ := []) M _ (@HOL.emptyBoundEnv _ M.families.toHOL) carrier _).2 (law u δ)

open Lowering

variable (f : FreshName (Product.sig L)) (c : Checked d a key f.key neg)
  {p : Mapping.Plan} (routes : p.val = [⟨key, f.key, .generated⟩])
  {H : Families O} (std : @FromLem.Standard O d.development.world.types L H)
  {m : Nat} (σ' : Fin m → Ty O 0)

include c routes in
theorem required (r : Core.Ref (fragment p d.development.world L (declaration a L f neg covers).target) m) :
    Required ((declaration a L f neg covers).expand (Product.model std)) σ' r := by
  let b := d.development
  let _ := b.world.types
  let D := declaration a L f neg covers
  let N := D.expand (Product.model std)
  obtain ⟨s, x, args⟩ := r
  cases x with
  | equality => exact c.realized
  | pair h =>
    let τ : Fin 2 → Ty O 0 := fun i => (ty L (args i)).subst σ'
    have data := b.world.dataLaw (by rw [b.files.extension.rules_eq]; rfl)
    have coords : ∀ x y, HEq ((Product.mkT L (τ 0) (τ 1)).closed (N.reduct D.inclusion) x y) (x, y) := by
      rw [show N.reduct D.inclusion = Product.model std from D.reduct_expand _]
      exact Product.model_coordinates std _ _
    rw [Product.mkT_args L τ] at coords
    exact ⟨data, coords⟩
  | named r =>
    have route := List.mem_singleton.mp (routes ▸ r.listed)
    have id : r.route.source = c.exported.key := (congrArg Mapping.Route.source route).trans c.canonical.symm
    have eq : s = Lowering.Comparator.scheme a :=
      (Sigma.mk.inj (Option.some.inj (r.resolved.symm.trans (id ▸ c.exported.found)))).1
    subst s
    apply (hol4_import_iff c.exported r id args N σ').2
    let τ := fun i => (ty L (args i)).subst σ'
    have body := meaning c L f covers (N.reduct D.inclusion) τ (value_ty std τ a)
    have value := (D.equation_iff N τ).1 (D.expand_models _ τ)
    simp only [route]
    exact (heq_of_eq value).trans body

include c routes in
theorem models (sep : L.Separated) :
    let D := declaration a L f neg covers
    ∃ K : KernelModel O, @FromLem.Standard O d.development.world.types L K.families ∧
      (∀ τ, (kernelRoom O).Sat (.mk K) (D.equation τ).lower) ∧
      (∀ A B, (kernelRoom O).Sat (.mk K) (Product.equations L A B).lower) ∧
      (∀ m (σ : Fin m → Ty O 0) (r : Core.Ref (fragment p d.development.world L D.target) m),
        Required (K.restrict D.target) σ r) := by
  intro D
  obtain ⟨H, std⟩ := realize_types sep d.development.world.types
  let M := Product.model std
  let N := D.expand M
  refine ⟨N.toKernel, std, ?_, ?_, ?_⟩
  · intro τ
    rw [sat_lower, Model.restrict_toKernel]
    exact D.expand_models M τ
  · intro A B
    have eq : N.toKernel.restrict (Product.sig L) = M :=
      (congrArg (Model.reduct D.inclusion) N.restrict_toKernel).trans (D.reduct_expand M)
    rw [sat_lower, eq]
    exact (Product.equations_iff M A B).2 (Product.model_laws std A B)
  · intro m σ r
    rw [Model.restrict_toKernel]
    exact required L covers f c routes std σ r

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator
