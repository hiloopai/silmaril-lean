module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Defs
public import Silmaril.Logic.HOL4.Definition.Parallel.Thms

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

section

variable {O : TypeOps} {S : Signature O}
variable (A : Ty O n) (fresh : FreshName S) (covers : ∀ i, i ∈ (cmpTy A).vars)
  (c : Checked d a key fresh.key neg) (K : KernelModel O) (σ : Fin n → Ty O 0)
  (δ : Core.TyEnv n) (e : @Core.Val _ d.development.world.types δ a ≃ Value K.families (A.subst σ))

theorem kernel_via_iff (ν : @HOL.FreeEnv _ K.families.toHOL) :
    letI := K.families.toHOL
    letI := K.terms
    let f := atType A fresh neg covers
    (∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (f.ref (Γ := []) σ).lower.tm
      (f.scheme.type.subst σ).lower v ∧ HEq v (c.via δ e)) ↔
      (kernelRoom O).Sat (.mk K) (f.equation σ).lower := by
  let f := atType A fresh neg covers
  let M := (K.restrict f.target).reduct f.inclusion
  have agrees x y : c.via δ e x y = true ↔ if neg then x ≠ y else x = y := by
    unfold Checked.via
    refine (law c δ (e.symm x) (e.symm y)).trans ?_
    simp only [ne_eq, e.symm.injective.eq_iff]
  have body : HEq (f.meaning M σ) (c.via δ e) := by
    cases neg
    · exact (eqT_heq_iff (Δ := []) M _ (@HOL.emptyBoundEnv _ M.families.toHOL) rfl _).mpr agrees
    · exact (neT_heq_iff (Δ := []) M _ (@HOL.emptyBoundEnv _ M.families.toHOL) rfl _).mpr agrees
  exact f.eval_heq_iff (Γ := []) K σ body ν (@HOL.emptyBoundEnv _ K.families.toHOL)

end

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

section

variable {O : TypeOps} {L : Library O} {p : Mapping.Plan} {S : Signature O}
  {I : Type} (xs : I → Export d L) (K : KernelModel O)
  (std : @FromLem.Standard O d.development.world.types L K.families)
  {m : Nat} (σ : Fin m → Ty O 0)

include std in
private theorem named (x : Export d L)
    (holds : ∀ τ, (kernelRoom O).Sat (.mk K) (x.decl.equation τ).lower)
    {s : Core.Scheme} (r : Mapping.Visible p d.development.world L S s)
    (route : r.route = x.route) (args : Fin s.arity → Core.Ty m) :
    Required (K.restrict S) σ ⟨s, .named r, args⟩ := by
  have id := (congrArg Mapping.Route.source route).trans x.checked.canonical.symm
  have eq : s = Lowering.Comparator.scheme x.operand :=
    (Sigma.mk.inj (Option.some.inj (r.resolved.symm.trans (id ▸ x.checked.exported.found)))).1
  subst s
  apply (hol4_import_iff x.checked.exported r id args (K.restrict S) σ).2
  let τ := fun i => (ty L (args i)).subst σ
  have body := meaning x.checked L x.name x.covers ((K.restrict x.decl.target).reduct x.decl.inclusion)
    τ (value_ty std τ x.operand)
  have val := (x.decl.equation_iff _ τ).1 ((sat_lower _ _).1 (holds τ))
  simp only [KernelModel.restrict, route]
  exact (heq_of_eq val).trans body

include std in
private theorem uses [Nonempty I] (pairs : K.restrict (Product.sig L) = Product.model std)
    (holds : ∀ i τ, (kernelRoom O).Sat (.mk K) ((xs i).decl.equation τ).lower)
    (routes : ∀ r ∈ p.val, ∃ i, r = (xs i).route)
    (r : Core.Ref (fragment p d.development.world L S) m) : Required (K.restrict S) σ r := by
  let b := d.development
  let _ := b.world.types
  obtain ⟨s, x, args⟩ := r
  cases x with
  | equality => exact (xs (Classical.arbitrary I)).checked.realized
  | pair h =>
    let τ : Fin 2 → Ty O 0 := fun i => (ty L (args i)).subst σ
    have data := b.world.dataLaw (by rw [b.files.extension.rules_eq]; rfl)
    have coords : ∀ x y, HEq ((Product.mkT L (τ 0) (τ 1)).closed (K.restrict _) x y) (x, y) := by
      rw [pairs]
      exact Product.model_coordinates std _ _
    rw [Product.mkT_args L τ] at coords
    exact ⟨data, coords⟩
  | named r =>
    obtain ⟨i, route⟩ := routes _ r.listed
    exact named K std σ (xs i) (holds i) r route args

theorem joint_models [Nonempty I] (distinct : Function.Injective (fun i => (xs i).name.key))
    (sep : L.Separated) :
    ∃ K : KernelModel O, @FromLem.Standard O d.development.world.types L K.families ∧
      (∀ A B, (kernelRoom O).Sat (.mk K) (Product.equations L A B).lower) ∧
      (∀ i τ, (kernelRoom O).Sat (.mk K) ((xs i).decl.equation τ).lower) ∧
      (∀ (p : Mapping.Plan), (∀ r ∈ p.val, ∃ i, r = (xs i).route) →
        ∀ S m (σ : Fin m → Ty O 0) (r : Core.Ref (fragment p d.development.world L S) m),
          Required (K.restrict S) σ r) := by
  obtain ⟨H, h⟩ := realize_types sep d.development.world.types
  obtain ⟨K, parent, child⟩ := Definition.parallel_models (fun i => (xs i).decl) (Product.model h) distinct
  have fam : K.families = H := congrArg Model.families parent
  subst H
  have holds : ∀ i τ, (kernelRoom O).Sat (.mk K) ((xs i).decl.equation τ).lower := by
    intro i τ
    rw [sat_lower, child i]
    exact (xs i).decl.expand_models _ τ
  refine ⟨K, h, ?_, holds, ?_⟩
  · intro A B
    rw [sat_lower, parent]
    exact (Product.equations_iff _ _ _).mpr (Product.model_laws h A B)
  · intro p routes S m σ r
    exact uses xs K h σ parent holds routes r

end

variable (f : FreshName (Product.sig L)) (c : Checked d a key f.key neg)
  {p : Mapping.Plan} (routes : p.val = [⟨key, f.key, .generated⟩])
  {H : Families O} (std : @FromLem.Standard O d.development.world.types L H)
  {m : Nat} (σ' : Fin m → Ty O 0)

private def single (_ : Unit) : Export d L := ⟨n, a, key, f, neg, covers, c⟩

include routes in
private theorem only : ∀ r ∈ p.val, ∃ i, r = (single L covers f c i).route :=
  fun _ h => ⟨(), List.mem_singleton.mp (routes ▸ h)⟩

include c routes in
theorem required (r : Core.Ref (fragment p d.development.world L (declaration a L f neg covers).target) m) :
    Required ((declaration a L f neg covers).expand (Product.model std)) σ' r := by
  let D := declaration a L f neg covers
  let M := Product.model std
  let N := D.expand M
  have parent : N.toKernel.restrict (Product.sig L) = M :=
    (congrArg (Model.reduct D.inclusion) N.restrict_toKernel).trans (D.reduct_expand M)
  have eq : ∀ τ, (kernelRoom O).Sat (.mk N.toKernel) (D.equation τ).lower := by
    intro τ
    rw [sat_lower, N.restrict_toKernel]
    exact D.expand_models _ τ
  have ok := uses (single L covers f c) N.toKernel std σ' parent (fun _ => eq) (only L covers f c routes) r
  rwa [N.restrict_toKernel] at ok

include c routes in
theorem models (sep : L.Separated) :
    let D := declaration a L f neg covers
    ∃ K : KernelModel O, @FromLem.Standard O d.development.world.types L K.families ∧
      (∀ τ, (kernelRoom O).Sat (.mk K) (D.equation τ).lower) ∧
      (∀ A B, (kernelRoom O).Sat (.mk K) (Product.equations L A B).lower) ∧
      (∀ m (σ : Fin m → Ty O 0) (r : Core.Ref (fragment p d.development.world L D.target) m),
        Required (K.restrict D.target) σ r) := by
  obtain ⟨K, h, pairs, holds, ok⟩ := joint_models (single L covers f c) (fun _ _ _ => rfl) sep
  exact ⟨K, h, holds (), pairs, ok p (only L covers f c routes) _⟩

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator
