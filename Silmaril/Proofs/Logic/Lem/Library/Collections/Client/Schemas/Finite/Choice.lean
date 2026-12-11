module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Sound
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice.Proofs
open Core Elaboration Literals
variable {w : World} (L : LogicLib w) (Q : Full w) (k : Codec w) (h : Carriers w.types)
  {e : Structural L Q} {key : Key} {f : SetEqual L Q e} {g : Factory L Q f key}

theorem ident {d} {Γ : Ctx 1 d} {a : Ty 1} (z : w.frag.Const ⟨1,a⟩)
    (δ : TyEnv 1) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (Lists.Inline.Literal.ident a z).eval w.runtime δ ρ = w.runtime _ z δ :=
  letI := w.types
  eq_of_heq ((Ref.mk ⟨1,a⟩ z Ty.param).eval_term a.subst_id w.runtime δ ρ)

theorem equal (eq : Equal L Q e) (δ : TyEnv 1) (D : @Val 1 w.types δ (Ordered.Consumer.dict Var))
    (x y : (δ 0).carrier) : w.runtime _ eq.sym δ D x y = true ↔ x = y := by
  let _ := w.types
  rw [eq.agrees]
  simp only [equalBody, Term.value, Term.eval]
  erw [ident, e.agrees]
  exact Basic.structural_law L Q δ x y

theorem set_equal (cmp : SetEqual L Q e) (δ : TyEnv 1) (z : Bool)
    (x y : @Val 1 w.types δ Pred) : w.runtime _ cmp.sym δ z x y = true ↔ x = y := by
  let _ := w.types
  let θ : TyEnv 1 := fun _ => Pred.denote δ
  rw [cmp.agrees]
  change w.runtime _ e.sym θ x y = true ↔ _
  erw [e.agrees]
  exact Basic.structural_law L Q θ x y

theorem null_spec (on : w.rules.isSome) (no : Null L Q k g) (δ : TyEnv 1) (z : Bool)
    (x : @Val 1 w.types δ Pred) : w.runtime _ no.sym δ z x = true ↔ h.elts δ Var x = ∅ := by
  let _ := w.types
  rw [no.agrees]
  simp only [nullBody, Term.value, Term.eval]
  erw [Term.eval_map, w.dataLaw on, ident, g.agrees, k.write_eq]
  simp only [factory, Term.value, Term.eval, Term.eval_map, w.dataLaw on]
  erw [ident]
  change w.runtime _ f.sym δ z x ((h.pred δ Var).symm (fun _ => false)) = true ↔ _
  erw [set_equal, Equiv.eq_symm_apply, Sets.equal_iff]
  simp [Sets.elements, Carriers.elts]

variable {A : TypeModel} (j : Carriers A) (c : Symbol w .choose)
  (chosen : ∃ off, Realized .choose (j.choose off) w.frame)

include chosen in
theorem sing_valid (eq : Equal L Q e) :
    (sing L Q k eq c).holds (Development.runtime w) := by
  obtain ⟨off, law⟩ := chosen
  have hd : w.types = A := law.choose
  subst A
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ singCtx at ρ
  apply (Sugar.eval_all δ ρ Q _).mpr
  intro x
  erw [Finite.Proofs.bind_eq]
  simp only [Term.eval]
  erw [ident, equal]
  unfold inst
  erw [eq_of_heq ((Ref.mk _ c.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _),
    Schemas.Proofs.law c law, k.write_eq]
  let t : Term w.frag (singCtx.push Var) (Sugar.setTy Var) := L.setLiteral (.full Q) [.var 0]
  let s := (j.pred δ Var).symm (t.eval w.runtime δ (ρ.push (a := Var) x))
  change j.choose off δ s = x
  have only : j.elts δ Var s = {x} := by
    ext y
    change j.pred δ Var s y = true ↔ _
    unfold s t
    erw [Equiv.apply_symm_apply, Sugar.eval_setLiteral]
    constructor
    · rintro ⟨a, ha, h⟩; rw [List.mem_singleton.mp ha] at h; exact h.symm
    · intro h; exact ⟨.var 0, List.mem_singleton.mpr rfl, h.symm⟩
  have hit := j.choose_mem δ s off (only.symm ▸ Set.singleton_nonempty x)
  rwa [only] at hit

include chosen in
theorem member_valid (on : w.rules.isSome) (no : Null L Q k g) (m : Symbol w .member)
    (hm : Realized .member (Schemas.member j) w.frame) :
    (member L Q k no c m).holds (Development.runtime w) := by
  obtain ⟨off, law⟩ := chosen
  have hd : w.types = A := law.choose
  subst A
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ (context Pred) at ρ
  apply (Sugar.eval_binary L δ ρ .imp _ _).mpr
  intro ne
  erw [Sugar.eval_neg] at ne
  simp only [Term.eval] at ne
  erw [ident, null_spec L Q k j on] at ne
  simp only [Term.eval, inst]
  erw [eq_of_heq ((Ref.mk _ m.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ ρ),
    eq_of_heq ((Ref.mk _ c.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ ρ),
    Schemas.Proofs.law m hm, Schemas.Proofs.law c law]
  exact j.choose_mem δ _ off (Set.nonempty_iff_ne_empty.mpr ne)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice.Proofs
