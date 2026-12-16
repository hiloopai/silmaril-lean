module

public import Silmaril.SSA.DataImplementation.HeapExample.Defs

public section

namespace SSA.Ref.DataImplementation.HeapExample.Proofs

open Nom SepAlg Machine
open ImplementationMaps (input ValidModel)

private theorem target_valid : ValidModel (Std.specs ℕ) :=
  ⟨Std.equivariant, Std.noInvent, Heap.w1, Std.w2, Std.specs_valid, fun _ _ _ _ h => h.elim⟩

private theorem vz {S : Sig} (I : Model ℕ S (Heap ℕ)) {A Γ} (γ : I.env (A :: Γ)) :
    I.val (.var .z) γ = γ.2 := by simp only [Model.val, Model.var]

private theorem vs {S : Sig} (I : Model ℕ S (Heap ℕ)) {B A Γ} (γ : I.env (B :: A :: Γ)) :
    I.val (.var (.s .z)) γ = γ.1.2 := by simp only [Model.val, Model.var]

private theorem arg_z {S : Sig} {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    (Tm.var .z).subst (ImplementationMaps.argument v) = v := by
  simp only [Tm.subst, Tm.up_pure]
  rfl

theorem open_contract (f : source.EOp) :
    values.OpenContract calls (Std.specs ℕ) (HeapTypicality.effects ℕ) specs f := by
  cases f with
  | none =>
    refine ⟨(HeapTypicality.effects ℕ).one, ⟨by simp [specs], ?_⟩, fun _ => trivial⟩
    refine Der.conseq (Der.app Der.stoup _ (Fx.one_le _)) ?_
    intro γ w hw
    have ev : target.val (Tm.subst (ImplementationMaps.argument (image.value (input specs none)))
        (.var .z)) γ = γ.1.2 := by
      erw [arg_z]
      simp only [input, Image.value, Image.var]
      exact vs target γ
    simp only [Values.assn, Spec.preAt, Spec.postAt, Assn.subst, input, Model.val, Model.var] at *
    erw [ev]
    exact hw
  | some f =>
    cases f <;> refine ⟨_, ⟨Option.some.inj, .var .z, ?_, ?_, rfl⟩, False.elim⟩
    all_goals ext γ w
    all_goals simp only [Values.assn, input, Spec.preAt, Spec.postAt, Image.value, Image.var, Model.val, Model.var]
    all_goals first | rfl | erw [vs, vz]; rfl

theorem echo_step (x : model.ty data) (w : Heap ℕ) :
    model.mach.step ⟨none, x⟩ w = some {Res.mk ∅ (x, w)} := by
  have e : (calls none).tree x = Tree.ret x := by
    simp only [calls, Call.tree, RTm.den]
    erw [vz]; rfl
  change ImplementationMaps.collapse target.M (recode (.refl _) ((calls none).tree x)) w = _
  erw [e, recode, Tree.ret_bind]
  exact ImplementationMaps.collapse_return x w

private theorem value_z {S T : Sig} (F : Image S T) {Γ : Ctx S} {A : S.Ty} :
    F.value (Γ := A :: Γ) (.var .z) = .var .z := by simp only [Image.value, Image.var]

theorem equation_image :
    Der (Std.specs ℕ) (HeapTypicality.effects ℕ) (.eqReg (values.label (.arr data .emp Fx.one))
      (values.term calls calling) (values.term calls returning) (values.assn .emp)) := by
  let y : Tm Std.sig .pure [payload] payload := .var .z
  let k : RTm target [payload, payload] (.arr payload) .reg := .app .stoup (.var .z)
  let L : LTyR target [payload] (.arr payload) := .arr payload .emp Fx.one
  have dk : Der (Std.specs ℕ) (HeapTypicality.effects ℕ) (.lab .part L k.lam L) :=
    Der.lam (L := L) (𝓔 := HeapTypicality.effects ℕ) (P := .emp) (ε := Fx.one)
      (.app .stoup (.var .z) (Fx.one_le _))
  have d : Der (Std.specs ℕ) (HeapTypicality.effects ℕ) (.reg .part L (.app .stoup y) .emp Fx.one) :=
    .app .stoup y (Fx.one_le _)
  have dk' : Der (Std.specs ℕ) (HeapTypicality.effects ℕ) (.reg .part L (.app k.lam y) .emp Fx.one) :=
    .app dk y (Fx.one_le _)
  have dkval : k.subst₁ y = .app .stoup y := by
    simp only [k, RTm.subst₁, RTm.subst, Tm.subst, Tm.up_pure]
    rfl
  have beta := Der.arrBeta dk' (dkval.symm ▸ d)
  rw [dkval] at beta
  have both := Der.transReg (Der.stoupBetaReg (Der.sletReg dk d) dk') beta
  simp only [calling, returning, Values.term, calls, Call.run, RTm.subst, Image.value, Image.var]
  erw [arg_z, value_z, value_z]
  exact both

theorem safe_calling (P : Assn model [data]) : SafeReg calling P := by
  intro γ h hp g w j
  have e : calling.den γ = model.act none γ.2 := by
    simp only [calling, RTm.den]
    have arg := vz model γ
    have ret (a : model.ty data) := vz model (Γ := [data]) (A := data) (γ, a)
    erw [arg]
    exact (congrArg _ (funext (fun x => congrArg Tree.ret (ret x)))).trans (Tree.bind_ret _)
  rw [e]
  intro hf
  have hn : model.mach.step ⟨none, γ.2⟩ w = none := (faults_op_iff (M := model.M)).mp hf
  rw [echo_step] at hn
  cases hn

theorem valid : ValidModel specs := by
  apply values.reduct_valid calls rfl target_valid open_contract
  intro Γ l L r s P ax
  cases ax
  refine ⟨trivial, trivial, safe_calling _, by
    intro γ _ _ _ _ _
    simp only [returning, RTm.den]
    exact not_faults_ret (M := model.M), ?_⟩
  exact Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid target_valid.axioms
    equation_image

end SSA.Ref.DataImplementation.HeapExample.Proofs
