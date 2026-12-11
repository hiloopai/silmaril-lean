module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Proofs
open Core Elaboration Literals

variable {w : World} (h : Carriers w.types) (L : LogicLib w) (k : Codec w) (Q : Full w)

section
variable {n d : Nat} {Γ : Ctx n d} {a b : Ty n} (δ : TyEnv n) (ρ : @Env n d w.types δ Γ)

private theorem visit_iff (s : Term w.frag Γ (set a)) (f : Term w.frag (Γ.push a) (Sugar.setTy b))
    (y : @Val n w.types δ b) :
    letI := w.types
    (visit L k Q s f).eval w.runtime δ ρ y = true ↔
      ∃ x ∈ h.elts δ a (s.eval w.runtime δ ρ), f.eval w.runtime δ (ρ.push x) y = true := by
  let _ := w.types
  unfold visit
  erw [Sugar.eval_union, bind_eq]
  simp only [Sugar.Domain.mem, Term.eval]
  erw [k.read_eq]; rfl

private theorem emit_iff (test : Test w a) (t : Term w.frag Γ a) (y : @Val n w.types δ a) :
    letI := w.types
    (emit L test t).eval w.runtime δ ρ y = true ↔ t.eval w.runtime δ ρ = y := by
  let _ := w.types
  unfold emit
  erw [Sugar.eval_branch, ite_eq_left rfl, Sugar.eval_setLiteral]
  simp only [List.mem_singleton, exists_eq_left]

end

theorem big_spec (z : Big L k Q) (δ : TyEnv 1) (B : Bool) (xs : @Val 1 w.types δ (set Pred)) :
    h.elts δ Var (w.runtime _ z.sym δ B xs) = {x | ∃ s ∈ h.elts δ Pred xs, x ∈ h.elts δ Var s} := by
  let _ := w.types
  rw [z.agrees]
  ext x
  change h.pred δ Var _ x = true ↔ _
  simp only [big, Term.value, Term.eval]
  erw [k.write_eq, Equiv.apply_symm_apply, visit_iff h]
  refine exists_congr fun s => and_congr Iff.rfl ?_
  erw [visit_iff h]
  trans ∃ y ∈ h.elts δ Var s, y = x
  · refine exists_congr fun y => and_congr Iff.rfl ?_
    erw [emit_iff]; rfl
  · simp

variable (δ : TyEnv 2) (B C : Bool) (s : @Val 2 w.types δ (set left))

theorem image_spec (z : Image L k Q) (f : (δ 0).carrier → (δ 1).carrier) :
    h.elts δ right (w.runtime _ z.sym δ B C f s) = f '' h.elts δ left s := by
  let _ := w.types
  rw [z.agrees]
  ext y
  change h.pred δ right _ y = true ↔ _
  simp only [image, Term.value, Term.eval]
  erw [k.write_eq, Equiv.apply_symm_apply, visit_iff h]
  refine exists_congr fun x => and_congr Iff.rfl ?_
  erw [emit_iff]; rfl

private theorem pairs_iff {d : Nat} {Γ : Ctx 2 d} (ρ : @Env 2 d w.types δ Γ)
    (a : Term w.frag Γ (set left)) (b : Term w.frag (Γ.push left) (set right))
    (p : (δ 0).carrier × (δ 1).carrier) :
    letI := w.types
    p ∈ h.elts δ both ((pairs L k Q a b).eval w.runtime δ ρ) ↔
      p.1 ∈ h.elts δ left (a.eval w.runtime δ ρ) ∧ p.2 ∈ h.elts δ right (b.eval w.runtime δ (ρ.push p.1)) := by
  let _ := w.types
  change h.pred δ both _ p = true ↔ _
  simp only [pairs, Term.eval]
  erw [k.write_eq, Equiv.apply_symm_apply, visit_iff h]
  trans ∃ x ∈ h.elts δ left (a.eval w.runtime δ ρ),
    ∃ y ∈ h.elts δ right (b.eval w.runtime δ (ρ.push x)), (x,y) = p
  · refine exists_congr fun x => and_congr Iff.rfl ?_
    erw [visit_iff h]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    erw [emit_iff]
    simp only [Term.eval]
    erw [L.data.eval]; rfl
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩; exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩; exact ⟨p.1,hx,p.2,hy,rfl⟩

theorem sigma_spec (z : Sigma L k Q) (f : (δ 0).carrier → @Val 2 w.types δ (set right)) :
    h.elts δ both (w.runtime _ z.sym δ B C s f) =
      {p | p.1 ∈ h.elts δ left s ∧ p.2 ∈ h.elts δ right (f p.1)} := by
  let _ := w.types
  rw [z.agrees]
  simp only [sigma, Term.value, Term.eval]
  exact Set.ext (fun p => pairs_iff h L k Q δ _ _ _ p)

theorem cross_spec (z : Cross L k Q) (t : @Val 2 w.types δ (set right)) :
    h.elts δ both (w.runtime _ z.sym δ B C s t) = (h.elts δ left s).prod (h.elts δ right t) := by
  let _ := w.types
  rw [z.agrees]
  simp only [cross, Term.value, Term.eval]
  exact Set.ext (fun p => pairs_iff h L k Q δ _ _ _ p)

theorem flattened_spec {u : Big L k Q} {m : Image L k Q} {arg : Term w.frag bindCtx .bool}
    (z : Bind L k Q u m arg) (f : (δ 0).carrier → @Val 2 w.types δ (set right)) :
    h.elts δ right (w.runtime _ z.sym δ B C f s) = {y | ∃ x ∈ h.elts δ left s, y ∈ h.elts δ right (f x)} := by
  let _ := w.types
  rw [z.agrees]
  let θ : TyEnv 1 := fun _ => δ 1
  let η : TyEnv 2 := fun i => (args₂ left (set right) i).denote δ
  let x : Bool := arg.eval w.runtime δ
    ((((Recursion.emptyEnv δ).push (a := .bool) B).push (a := .bool) C).push (a := family) f |>.push (a := set left) s)
  change h.elts θ Var (w.runtime _ u.sym θ C (w.runtime _ m.sym η B x f s)) = _
  erw [big_spec]
  change {y | ∃ a ∈ h.elts η right (w.runtime _ m.sym η B x f s), y ∈ h.elts δ right a} = _
  erw [image_spec]
  exact Set.ext fun y => ⟨fun ⟨_,⟨n,hn,eq⟩,hy⟩ => ⟨n,hn,eq ▸ hy⟩,
    fun ⟨n,hn,hy⟩ => ⟨f n,⟨n,hn,rfl⟩,hy⟩⟩

section
variable {n d : Nat} {a : Ty n} {Γ : Ctx n d} (θ : TyEnv n) (ρ : @Env _ _ w.types θ Γ)

private theorem ident (z : w.frag.Const ⟨n,a⟩) :
    letI := w.types
    (Lists.Inline.Literal.ident a z).eval w.runtime θ ρ = w.runtime _ z θ :=
  letI := w.types
  eq_of_heq ((Ref.mk ⟨n,a⟩ z Ty.param).eval_term a.subst_id w.runtime θ ρ)

private theorem member_iff (m : Symbol w .member) (ok : Realized .member (Schemas.member h) w.frame)
    (z : Term w.frag Γ .bool) (x : Term w.frag Γ a) (t : Term w.frag Γ (set a)) :
    letI := w.types
    (memberAt m z x t).eval w.runtime θ ρ = true ↔ x.eval w.runtime θ ρ ∈ h.elts θ a (t.eval w.runtime θ ρ) := by
  let _ := w.types
  change w.runtime _ m.sym (fun _ => a.denote θ) (z.eval w.runtime θ ρ) (x.eval w.runtime θ ρ) (t.eval w.runtime θ ρ) = true ↔ _
  erw [m.runtime_eq ok]; rfl
end

variable {D : TypeModel} (j : Carriers D) (m : Symbol w .member) (ok : Realized .member (Schemas.member j) w.frame)

include ok in
theorem big_valid (u : Big L k Q) (z : Term w.frag bigCtx .bool) :
    (bigLaw L k Q u m z).holds (Development.runtime w) := by
  have hd : w.types = D := ok.choose
  subst D
  let _ := w.types
  intro θ ρ
  change TyEnv 1 at θ
  change Env θ Laws.dictCtx at ρ
  apply (Sugar.eval_all θ ρ Q _).mpr
  intro x
  erw [Finite.bind_eq]
  apply (Sugar.eval_all θ _ Q _).mpr
  intro xs
  erw [Finite.bind_eq]
  apply (Sugar.eval_binary L θ _ .equiv _ _).mpr
  change _ ↔ _
  erw [member_iff j θ _ m ok, Sugar.eval_someWhere, Finite.bind_eq]
  simp only [Term.eval]
  erw [ident, big_spec]
  refine exists_congr fun a => ?_
  erw [Sugar.eval_binary L θ _ .conj]
  change _ ↔ True ∧ (_ ∧ _)
  rw [true_and]
  erw [member_iff j θ _ m ok, member_iff j θ _ m ok]; rfl

include ok in
theorem sigma_valid (u : Sigma L k Q) (z : Term w.frag sigmaCtx .bool) :
    (sigmaLaw L k Q u m z).holds (Development.runtime w) := by
  have hd : w.types = D := ok.choose
  subst D
  let _ := w.types
  intro θ ρ
  change TyEnv 2 at θ
  change Env θ sigmaCtx at ρ
  apply (Sugar.eval_binary L θ ρ .equiv _ _).mpr
  change _ ↔ _
  erw [Sugar.eval_binary L θ ρ .conj]
  change _ ↔ _ ∧ _
  erw [member_iff j θ _ m ok, member_iff j θ _ m ok, member_iff j θ _ m ok]
  simp only [Term.eval]
  erw [L.data.eval, ident, sigma_spec]; rfl

include h in
theorem cross_valid (on : w.rules.isSome) (u : Sigma L k Q) (c : Cross L k Q) {key : Key}
    {e : Choice.Structural L Q} {eq : Choice.SetEqual L Q e}
    (f : Choice.Factory L Q eq key) (z : Term w.frag crossCtx .bool) :
    (crossLaw L k Q u c f z).holds (Development.runtime w) := by
  let _ := w.types
  intro θ ρ
  change TyEnv 2 at θ
  change Env θ crossCtx at ρ
  let η : TyEnv 1 := fun _ => both.denote θ
  simp only [crossLaw, Development.runtime, Term.eval]
  erw [Term.eval_map, w.dataLaw on, ident, ident]
  change (w.runtime _ f.sym η (z.eval w.runtime θ ρ)).1 (w.runtime _ c.sym θ (ρ 0) (ρ 1) (ρ 2) (ρ 3))
    (w.runtime _ u.sym θ (ρ 0) (ρ 1) (ρ 2) (fun _ => ρ 3)) = true
  erw [f.agrees]
  simp only [Choice.factory, Term.value, Term.eval, Term.eval_map, w.dataLaw on]
  erw [ident]
  apply (Choice.set_equal eq η _ _ _).mpr
  apply (h.pred θ both).injective
  apply (Sets.equal_iff _ _).mpr
  change h.elts θ both _ = h.elts θ both _
  erw [cross_spec, sigma_spec]; rfl

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Proofs
